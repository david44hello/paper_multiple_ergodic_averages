-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial
namespace ProductMax
variable {X : Type*}

/-- Keep the weight `w` where `f` exceeds `a`. -/
def above (f : X → ℝ) (a : ℝ) (w : X → ℝ) : X → ℝ :=
  {x | a < f x}.indicator w

lemma above_apply (f : X → ℝ) (a : ℝ) (w : X → ℝ) (x : X) :
    above f a w x = if a < f x then w x else 0 := by
  simp [above, Set.indicator]

lemma above_nonneg {f w : X → ℝ} {a : ℝ} (hw : ∀ x, 0 ≤ w x) (x : X) :
    0 ≤ above f a w x := by
  rw [above_apply]
  split
  · exact hw x
  · exact le_rfl

/-- We use this real supremum only on bounded nonnegative inputs. -/
def maximal (T : X → X) (g : X → ℝ) (x : X) : ℝ :=
  ⨆ M : ℕ, avg T M g x

/-- Ordered composition, with no commutativity assumption. -/
def composeMax : List (X → X) → (X → ℝ) → X → ℝ
  | [], g => g
  | T :: J, g => maximal T (composeMax J g)

lemma avg_mono (T : X → X) (M : ℕ) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) (x : X) :
    avg T M f x ≤ avg T M g x := by
  unfold avg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h _) (by positivity)

lemma avg_le (T : X → X) (M : ℕ) {g : X → ℝ} {B : ℝ}
    (hb : 0 ≤ B) (hg : ∀ x, g x ≤ B) (x : X) :
    avg T M g x ≤ B := by
  refine (avg_mono T M hg x).trans ?_
  by_cases hM : M = 0
  · simpa [avg, hM] using hb
  · simp [avg, hM]

variable [MeasurableSpace X] {μ : Measure X} {f g w : X → ℝ} {T : X → X}

/-- The bounds need not be uniform in the truncation parameter. -/
structure Regular (g : X → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, g x ≤ B

lemma Regular.integrable [IsFiniteMeasure μ] (hg : Regular g) : Integrable g μ := by
  obtain ⟨B, _, hB⟩ := hg.bound
  apply Integrable.of_bound hg.meas.aestronglyMeasurable B
  exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg x)] using hB x

lemma Regular.avg_le_maximal (hg : Regular g) (T : X → X) (M : ℕ) (x : X) :
    avg T M g x ≤ maximal T g x := by
  obtain ⟨B, hb, hB⟩ := hg.bound
  exact le_ciSup (f := fun i => avg T i g x)
    ⟨B, Set.forall_mem_range.mpr fun i => avg_le T i hb hB x⟩ M

lemma Regular.maximal (hg : Regular g) (hT : Measurable T) :
    Regular (ProductMax.maximal T g) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Measurable.iSup
    intro M
    unfold avg
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      hg.meas.comp (hT.iterate (i + 1)))
  · intro x
    simpa [avg] using hg.avg_le_maximal T 0 x
  · obtain ⟨B, hb, hB⟩ := hg.bound
    exact ⟨B, hb, fun x => ciSup_le fun i => avg_le T i hb hB x⟩

lemma Regular.compose (hg : Regular g) {J : List (X → X)}
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) : Regular (composeMax J g) := by
  induction J with
  | nil => exact hg
  | cons T J ih =>
    obtain ⟨hT, hJ⟩ := List.forall_mem_cons.mp hJ
    exact (ih hJ).maximal hT.measurable

lemma Q_le_compose {J : List (X → X)} (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    (hg : Regular g) {ms : List ℕ} (hm : ms.length = J.length) (x : X) :
    Q J ms g x ≤ composeMax J g x := by
  induction J generalizing ms x with
  | nil => simp [Q, composeMax]
  | cons T J ih =>
    obtain ⟨hT, hJ⟩ := List.forall_mem_cons.mp hJ
    cases ms with
    | nil => simp at hm
    | cons M ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hm
      exact (avg_mono T M (ih hJ hm) x).trans ((hg.compose hJ).avg_le_maximal T M x)

lemma integrable_above (hf : Measurable f) (a : ℝ) (hw : Integrable w μ) :
    Integrable (above f a w) μ :=
  hw.indicator (measurableSet_lt measurable_const hf)

/-- The forward shift in `avg` costs nothing by measure preservation. -/
lemma maximal_measure_le [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (g : X → ℝ) (a : ℝ) :
    μ.real {x | a < maximal T g x} ≤ μ.real {x | a < birkhoffAverageSup T g x} := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine le_trans (measure_mono ?_) (hT.measure_preimage_le _)
  intro x hx
  obtain ⟨M, hM⟩ := exists_lt_of_lt_ciSup (show a < ⨆ i, avg T i g x from hx)
  change (a : EReal) < birkhoffAverageSup T g (T x)
  rw [birkhoffAverageSup, lt_iSup_iff]
  refine ⟨M, ?_⟩
  rw [EReal.coe_lt_coe_iff]
  simpa only [avg, Function.iterate_succ_apply, birkhoffAverage, birkhoffSum, smul_eq_mul] using hM

/-- The single-direction estimate in §5. Apply Mathlib's maximal ergodic theorem
and absorb the part of the input at most half the threshold. -/
theorem weak_one [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (hg : Regular g)
    {a : ℝ} (ha : 0 < a) :
    a * μ.real {x | a < maximal T g x} ≤ 2 * ∫ x, above g (a / 2) g x ∂μ := by
  let E := {x | a < birkhoffAverageSup T g x}
  have hi : Integrable (above g (a / 2) g) μ := integrable_above hg.meas _ hg.integrable
  have hle : (∫ x in E, g x ∂μ) ≤ μ.real E * (a / 2) + ∫ x, above g (a / 2) g x ∂μ := by
    calc
      _ ≤ ∫ x in E, a / 2 + above g (a / 2) g x ∂μ := by
        apply integral_mono hg.integrable.restrict ((integrable_const _).add hi.restrict)
        intro x
        change g x ≤ a / 2 + above g (a / 2) g x
        rw [above_apply]
        split <;> linarith
      _ ≤ _ := by
        rw [integral_add (integrable_const _) hi.restrict, setIntegral_const, smul_eq_mul]
        exact add_le_add le_rfl (setIntegral_le_integral hi (ae_of_all _ (above_nonneg hg.nonneg)))
  have hmax : a * μ.real E ≤ ∫ x in E, g x ∂μ :=
    mul_measureReal_lt_birkhoffAverageSup_le_integral μ hT hg.integrable a ha.le
  refine le_trans (mul_le_mul_of_nonneg_left (maximal_measure_le hT g a) ha.le) ?_
  change a * μ.real E ≤ _
  linarith

end ProductMax
end Spatial
