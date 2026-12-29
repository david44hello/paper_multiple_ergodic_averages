-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.HolderTail

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Finite exponents use the moment of the powered input. The replacement
of log |f| by log (|f|^p) only changes the constant, as proved below. -/
def HolderInput (μ : Measure X) (d : ℕ) (p : ℝ≥0∞) (f : X → ℂ) : Prop :=
  1 ≤ p ∧ if p = ∞ then ∃ D : ℝ, ∀ x, ‖f x‖ ≤ D
  else Integrable (fun x => holderMoment d (‖f x‖ ^ p.toReal)) μ

/-- Norm convergence on bounded lists of a fixed length. -/
def LimitAt (μ : Measure X) (k : ℕ) : Prop :=
  ∀ b : List (Slot X), b.length = k → System μ b → Bdd b → ∃ l, NormLimit μ 2 b l

/-- The bounded conclusion at these two cardinalities. -/
def HolderBounded (μ : Measure X) (s r : ℕ) : Prop :=
  ∀ j b : List (Slot X), j.length = s → b.length = r →
    System μ (j ++ b) → Bdd (j ++ b) → ∀ l, NormLimit μ 2 (j ++ b) l →
    Result μ (dirs j) (j ++ b) l

namespace Holder

def cut (B : ℕ) (z : ℂ) : ℂ := if (B : ℝ) < ‖z‖ then 0 else z

def cutSlot (B : ℕ) (i : Slot X) : Slot X := ⟨i.T, fun x => cut B (i.f x)⟩

def trunc (B : ℕ) (a : List (Slot X)) : List (Slot X) := a.map (cutSlot B)

lemma dirs_trunc (B : ℕ) (a : List (Slot X)) : dirs (trunc B a) = dirs a := by
  simp [dirs, trunc, List.map_map, Function.comp_def, cutSlot]

lemma system_trunc {a : List (Slot X)} (hs : System μ a) (B : ℕ) : System μ (trunc B a) := by
  constructor
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
    obtain ⟨hT, hf⟩ := hs.1 k hk
    exact ⟨hT, Measurable.ite (measurableSet_lt measurable_const hf.norm) measurable_const hf⟩
  · intro i hi j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hj
    exact hs.2 k hk l hl

lemma bdd_trunc (B : ℕ) (a : List (Slot X)) : Bdd (trunc B a) := by
  refine ⟨B, fun i hi x => ?_⟩
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
  change ‖cut B (k.f x)‖ ≤ (B : ℝ)
  unfold cut
  split
  · simp
  · exact le_of_not_gt ‹_›

lemma trunc_limit (J a : List (Slot X)) (hlim : LimitAt μ (J ++ a).length)
    (hb : HolderBounded μ J.length a.length) (hs : System μ (J ++ a)) (B : ℕ) :
    ∃ l, NormLimit μ 2 (trunc B (J ++ a)) l ∧
      Result μ (dirs J) (trunc B (J ++ a)) l := by
  have hs' := system_trunc hs B
  have hd' := bdd_trunc B (J ++ a)
  obtain ⟨l, hl⟩ := hlim _ (by simp [trunc]) hs' hd'
  refine ⟨l, hl, ?_⟩
  have eq : trunc B (J ++ a) = trunc B J ++ trunc B a := List.map_append
  rw [eq] at hs' hd' hl ⊢
  rw [← dirs_trunc B J]
  exact hb _ _ (by simp [trunc]) (by simp [trunc]) hs' hd' l hl

section
variable {ι : Type*} [Fintype ι]

/-- If truncation has removed a factor, the sum E of the powered tails
exceeds B. Thus every finite factor is bounded by E^(1/p), even if that
factor itself was left untouched. This avoids telescoping products. -/
lemma product_cut (z : ι → ℂ) (p : ι → ℝ≥0∞)
    (hs : ∑ i, (p i).toReal⁻¹ ≤ 1) (hp : ∀ i, 1 ≤ p i)
    {D : ℝ} (hd : 1 ≤ D) (hinf : ∀ i, p i = ∞ → ‖z i‖ ≤ D)
    {B : ℕ} (hB : D ≤ (B : ℝ)) :
    ‖(∏ i, z i) - ∏ i, cut B (z i)‖ ≤
      D ^ Fintype.card ι * ∑ i, if (B : ℝ) < ‖z i‖ ^ (p i).toReal then ‖z i‖ ^ (p i).toReal else 0 := by
  classical
  let w (i : ι) : ℝ := ‖z i‖ ^ (p i).toReal
  let v (i : ι) : ℝ := if (B : ℝ) < w i then w i else 0
  let E : ℝ := ∑ i, v i
  change _ ≤ D ^ Fintype.card ι * E
  have hv (i : ι) : 0 ≤ v i := by unfold v w; split <;> positivity
  have hw (i : ι) (h : (B : ℝ) < w i) : w i ≤ E := by
    calc
      w i = v i := by simp [v, h]
      _ ≤ E := Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)
  have hD : 0 ≤ D := zero_le_one.trans hd
  by_cases h : ∃ i, (B : ℝ) < ‖z i‖
  · obtain ⟨j, hj⟩ := h
    have hj' : p j ≠ ∞ := fun e => (not_le_of_gt hj) ((hinf j e).trans hB)
    have hwj : (B : ℝ) < w j := by
      apply hj.trans_le
      have hjp : (1 : ℝ) ≤ (p j).toReal := by simpa using ENNReal.toReal_mono hj' (hp j)
      exact (Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le ((hd.trans hB).trans hj.le) hjp)
    have hBE := hwj.le.trans (hw j hwj)
    have he := ((hd.trans hB).trans hBE)
    have he' := zero_lt_one.trans_le he
    have hle (i : ι) : ‖z i‖ ≤ D * E ^ (p i).toReal⁻¹ := by
      by_cases ht : p i = ∞
      · simpa [ht] using hinf i ht
      have hi : 0 < (p i).toReal := ENNReal.toReal_pos
        (zero_lt_one.trans_le (hp i)).ne' ht
      have hwi : w i ≤ E := (le_or_gt (w i) B).elim (fun t => t.trans hBE) (hw i)
      calc
        ‖z i‖ = w i ^ (p i).toReal⁻¹ := by
          unfold w
          rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hi.ne',
            Real.rpow_one]
        _ ≤ E ^ (p i).toReal⁻¹ := Real.rpow_le_rpow (by unfold w; positivity) hwi (by positivity)
        _ ≤ D * E ^ (p i).toReal⁻¹ := le_mul_of_one_le_left (by positivity) hd
    have hz : ∏ i, cut B (z i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [cut, hj])
    rw [hz, sub_zero, norm_prod]
    refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hle i)).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.rpow_sum_of_pos he']
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le he hs).trans (Real.rpow_one E).le) (by positivity)
  · push Not at h
    have hz (i : ι) : cut B (z i) = z i := by simp [cut, not_lt.mpr (h i)]
    simp only [hz, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hv i))
end

/-- For p = ∞ the powered input is identically 1, so its tails above
any positive integer vanish. -/
def power (a : List (Slot X)) (p : Fin a.length → ℝ≥0∞)
    (i : Fin a.length) (x : X) : ℝ := ‖(a.get i).f x‖ ^ (p i).toReal

variable {a : List (Slot X)} {p : Fin a.length → ℝ≥0∞} {s : ℕ}

lemma power_meas (hs : System μ a) (p : Fin a.length → ℝ≥0∞) (i : Fin a.length) :
    Measurable (power a p i) :=
  (hs.1 _ (a.get_mem i)).2.norm.pow measurable_const

lemma power_nonneg (a : List (Slot X)) (p : Fin a.length → ℝ≥0∞)
    (i : Fin a.length) (x : X) : 0 ≤ power a p i x :=
  Real.rpow_nonneg (norm_nonneg _) _

lemma input_moment [IsProbabilityMeasure μ]
    (hi : ∀ i, HolderInput μ (holderDim s i.val) (p i) (a.get i).f) (i : Fin a.length) :
    Integrable (fun x => holderMoment (holderDim s i.val) (power a p i x)) μ := by
  by_cases h : p i = ∞
  · simp only [power, h, ENNReal.toReal_top, Real.rpow_zero]
    exact integrable_const _
  · simpa [power, h] using (hi i).2

lemma infinity_bound
    (hi : ∀ i, HolderInput μ (holderDim s i.val) (p i) (a.get i).f) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i, p i = ∞ → ∀ x, ‖(a.get i).f x‖ ≤ D := by
  have h : ∀ i, ∃ d : ℝ, p i = ∞ → ∀ x, ‖(a.get i).f x‖ ≤ d := by
    intro i
    by_cases h : p i = ∞
    · obtain ⟨d, hd⟩ := (show ∃ d : ℝ, ∀ x, ‖(a.get i).f x‖ ≤ d by simpa [h] using (hi i).2)
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun e => (h e).elim⟩
  choose d hd using h
  obtain ⟨D, hD⟩ := (Set.finite_range d).bddAbove
  exact ⟨max 1 D, le_max_left _ _, fun i ht x =>
    ((hd i ht x).trans (hD (Set.mem_range_self i))).trans (le_max_right _ _)⟩

lemma map_prod (a : List (Slot X)) (f : Slot X → ℂ) :
    (a.map f).prod = ∏ i, f (a.get i) := by
  calc
    _ = ((List.ofFn a.get).map f).prod := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn, List.prod_ofFn]; rfl

lemma meas_A (hs : System μ a) (N : ℕ) : Measurable (A a N) := by
  unfold A term
  simp only [map_prod]
  apply measurable_const.mul
  apply Finset.measurable_fun_sum
  intro n _
  apply Finset.measurable_fun_prod
  intro i _
  obtain ⟨hT, hf⟩ := hs.1 (a.get i) (a.get_mem i)
  exact hf.comp (hT.measurable.iterate _)

/-- A common pointwise majorant for the truncation difference at a fixed length. -/
def majorant (a : List (Slot X)) (p : Fin a.length → ℝ≥0∞)
    (D : ℝ) (B N : ℕ) (x : X) : ℝ :=
  D ^ a.length * ∑ i, avg (a.get i).T N (tail B (power a p i)) x

lemma term_cut (hs : ∑ i, (p i).toReal⁻¹ ≤ 1) (hp : ∀ i, 1 ≤ p i)
    {D : ℝ} (hd : 1 ≤ D) (hinf : ∀ i, p i = ∞ → ∀ y, ‖(a.get i).f y‖ ≤ D)
    {B : ℕ} (hB : D ≤ (B : ℝ)) (n : ℕ) (x : X) :
    ‖term a n x - term (trunc B a) n x‖ ≤
      D ^ a.length * ∑ i, tail B (power a p i) ((a.get i).T^[n] x) := by
  simp only [term, trunc, List.map_map, map_prod, Function.comp_apply, cutSlot]
  have h := product_cut (fun i => (a.get i).f ((a.get i).T^[n] x)) p hs hp hd
    (fun i hi => hinf i hi _) hB
  rw [Fintype.card_fin] at h
  exact h

lemma A_cut (hs : ∑ i, (p i).toReal⁻¹ ≤ 1) (hp : ∀ i, 1 ≤ p i)
    {D : ℝ} (hd : 1 ≤ D) (hinf : ∀ i, p i = ∞ → ∀ y, ‖(a.get i).f y‖ ≤ D)
    {B : ℕ} (hB : D ≤ (B : ℝ)) (N : ℕ) (x : X) :
    ‖A a N x - A (trunc B a) N x‖ ≤ majorant a p D B N x := by
  unfold A
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ =>
      term_cut hs hp hd hinf hB (n+1) x))) (by positivity) |>.trans ?_
  unfold majorant avg
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  exact (mul_left_comm _ _ _).le

end Holder
end Spatial
