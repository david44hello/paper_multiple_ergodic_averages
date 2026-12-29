-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.HolderFava
public import Spatial.ProductMaxDyadic

/-!
# The rectangular maximal inequality

We follow the composition proof in §5 of *Pointwise convergence of multiple
ergodic averages after averaging the starting point*. For bounded inputs
`ProductMaxBase` controls a single maximal operator by Mathlib's maximal
ergodic theorem. The dyadic tail estimate in `ProductMaxDyadic` adds one
logarithm at each further direction. We take the union over input truncations
only after returning to finite rectangles.

`productMax_holderFava` gives the fixed-threshold interface.
`ProductMax.weak_rectangles_scaled` keeps the cutoff and normalizes the
logarithm at the threshold, with a constant depending only on dimension.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial
namespace ProductMax
variable {X : Type*}

/-- The same factor `countFactor (a / 2^d)` occurs at each induction step
because both the floor and the dimension decrease together. -/
def weakConstant (a : ℝ) (d : ℕ) : ℝ :=
  2 * (4 * countFactor (a / 2 ^ d)) ^ (d - 1)

lemma weakConstant_pos (a : ℝ) (d : ℕ) : 0 < weakConstant a d := by
  have := countFactor_pos (a / 2 ^ d)
  unfold weakConstant
  positivity

lemma weakConstant_succ (a : ℝ) {d : ℕ} (hd : 0 < d) :
    weakConstant a (d + 1) =
      2 * (2 * weakConstant (a / 2) d * countFactor (a / 2 / 2 ^ d)) := by
  have he (c : ℝ) : c ^ d = c ^ (d - 1) * c := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  unfold weakConstant
  rw [Nat.add_sub_cancel, pow_succ' (2 : ℝ) d, div_div, he (4 * _)]
  ring

lemma moment_nonneg (d : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ holderMoment d z :=
  mul_nonneg hz (pow_nonneg (logWeight_pos z).le _)

lemma moment_mono (d : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    holderMoment d x ≤ holderMoment d y := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simpa [holderMoment] using moment_nonneg d (hx.trans hxy)
  have hl : logWeight x ≤ logWeight y :=
    add_le_add le_rfl (max_le_max (Real.log_le_log h hxy) le_rfl)
  exact mul_le_mul hxy (pow_le_pow_left₀ (logWeight_pos x).le hl _)
    (pow_nonneg (logWeight_pos x).le _) (hx.trans hxy)

lemma moment_mul_log {d : ℕ} (hd : 0 < d) (z : ℝ) :
    holderMoment d z * logWeight z = holderMoment (d + 1) z := by
  unfold holderMoment logWeight
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd, Nat.add_sub_cancel]

/-- Truncate before passing to the composition of maximal operators. -/
def cap (g : X → ℝ) (n : ℕ) (x : X) : ℝ := min (g x) n

def rectangles (J : List (X → X)) (t : ℝ) (g : X → ℝ) : Set X :=
  {x | ∃ ms : List ℕ, ms.length = J.length ∧ t < Q J ms g x}

lemma Q_mono (J : List (X → X)) (ms : List ℕ) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) (x : X) : Q J ms f x ≤ Q J ms g x := by
  induction J generalizing ms x with
  | nil => exact h x
  | cons T J ih =>
    cases ms with
    | nil => exact h x
    | cons M ms => exact avg_mono T M (ih ms) x

lemma Q_div (J : List (X → X)) (ms : List ℕ) (g : X → ℝ) (t : ℝ) (x : X) :
    Q J ms (fun y => g y / t) x = Q J ms g x / t := by
  induction J generalizing ms x with
  | nil => rfl
  | cons T J ih =>
    cases ms with
    | nil => rfl
    | cons M ms => simp only [Q, avg, ih, ← Finset.sum_div, mul_div_assoc]

/-- Each individual rectangle samples finitely many values, so its average is
eventually unchanged by truncation, pointwise with no exceptional set. -/
lemma Q_cap (J : List (X → X)) (ms : List ℕ) (g : X → ℝ) (x : X) :
    ∀ᶠ n : ℕ in atTop, Q J ms (cap g n) x = Q J ms g x := by
  have hcap (x : X) : ∀ᶠ n : ℕ in atTop, cap g n x = g x := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g x))] with n hn
    exact min_eq_left hn
  induction J generalizing ms x with
  | nil => exact hcap x
  | cons T J ih =>
    cases ms with
    | nil => exact hcap x
    | cons M ms =>
      have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range M,
          Q J ms (cap g n) (T^[i + 1] x) = Q J ms g (T^[i + 1] x) :=
        (eventually_all_finset _).mpr fun i _ => ih ms _
      filter_upwards [hall] with n hn
      exact congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl hn)

lemma above_moment_mono {f g : X → ℝ} (d : ℕ) (a : ℝ)
    (hn : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) (x : X) :
    above f a (fun y => holderMoment d (f y)) x ≤
      above g a (fun y => holderMoment d (g y)) x := by
  by_cases hx : a < f x
  · rw [above_apply, above_apply, ite_eq_left hx, ite_eq_left (hx.trans_le (h x))]
    exact moment_mono _ (hn x) (h x)
  · rw [above_apply, ite_eq_right hx]
    exact above_nonneg (fun y => moment_nonneg _ ((hn y).trans (h y))) x

variable [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}

lemma Regular.moment (hg : Regular g) (d : ℕ) :
    Regular (fun x => holderMoment d (g x)) := by
  obtain ⟨B, hb, hB⟩ := hg.bound
  refine ⟨?_, fun x => moment_nonneg d (hg.nonneg x),
    holderMoment d B, moment_nonneg d hb, fun x => moment_mono d (hg.nonneg x) (hB x)⟩
  have := hg.meas
  unfold holderMoment
  fun_prop

/-- The threshold is allowed to vary above `a` so that the induction hypothesis
applies at every dyadic level. The input cutoff is halved at each step. -/
theorem weak_compose [IsFiniteMeasure μ] {J : List (X → X)}
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hne : J ≠ []) {a : ℝ} (ha : 0 < a)
    (hg : Regular g) {t : ℝ} (ht : a ≤ t) :
    t * μ.real {x | t < composeMax J g x} ≤ weakConstant a J.length *
      ∫ x, above g (t / 2 ^ J.length) (fun y => holderMoment J.length (g y)) x ∂μ := by
  induction J generalizing a t with
  | nil => exact (hne rfl).elim
  | cons T J ih =>
    obtain ⟨hT, hJ⟩ := List.forall_mem_cons.mp hJ
    by_cases hj : J = []
    · subst J
      simpa [composeMax, holderMoment, weakConstant] using weak_one hT hg (ha.trans_le ht)
    have hd := List.length_pos_iff.mpr hj
    have hweak (u : ℝ) (hu : a / 2 ≤ u) := ih hJ hj (half_pos ha) hu
    have hi' : Integrable (fun x => holderMoment J.length (g x) * logWeight (g x)) μ := by
      simp_rw [moment_mul_log hd]
      exact (hg.moment _).integrable
    have htail := tail_of_weak (hg.compose hJ) hg.meas (hg.moment J.length).nonneg
      (hg.moment J.length).integrable hi' (half_pos ha) (by positivity)
      (weakConstant_pos _ _) hweak
      (div_le_div_of_nonneg_right ht (show (0 : ℝ) ≤ 2 by norm_num))
    simp_rw [moment_mul_log hd] at htail
    refine (weak_one hT (hg.compose hJ) (ha.trans_le ht)).trans ?_
    rw [List.length_cons, weakConstant_succ a hd, pow_succ', ← div_div,
      mul_assoc (2 : ℝ) (2 * _ * _)]
    exact mul_le_mul_of_nonneg_left htail (by norm_num)

lemma regular_cap (hg : Measurable g) (hn : ∀ x, 0 ≤ g x) (n : ℕ) :
    Regular (cap g n) :=
  ⟨hg.min measurable_const, fun x => le_min (hn x) (Nat.cast_nonneg n),
    n, Nat.cast_nonneg _, fun _ => min_le_right _ _⟩

lemma measure_rectangles (μ : Measure X) (J : List (X → X)) (t : ℝ) (g : X → ℝ) :
    μ (rectangles J t g) = ⨆ n, μ (rectangles J t (cap g n)) := by
  let E (n : ℕ) := rectangles J t (cap g n)
  have hmono : Monotone E := by
    intro n m hnm x hx
    obtain ⟨ms, hm, ht⟩ := hx
    have hnm' : ∀ y, cap g n y ≤ cap g m y :=
      fun _ => min_le_min le_rfl (Nat.cast_le.mpr hnm)
    exact ⟨ms, hm, ht.trans_le (Q_mono J ms hnm' x)⟩
  have heq : rectangles J t g = ⋃ n, E n := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨ms, hm, ht⟩
      obtain ⟨n, hn⟩ := (Q_cap J ms g x).exists
      exact ⟨n, ms, hm, by rwa [hn]⟩
    · rintro ⟨n, ms, hm, ht⟩
      have hn : ∀ y, cap g n y ≤ g y := fun _ => min_le_left _ _
      exact ⟨ms, hm, ht.trans_le (Q_mono J ms hn x)⟩
  rw [heq]
  exact hmono.measure_iUnion

/-- Product maximal inequality with the input cutoff retained, for unbounded
nonnegative functions on any finite measure space. The same constant works
for every threshold at least `a`. -/
theorem weak_rectangles [IsFiniteMeasure μ] {J : List (X → X)}
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hne : J ≠ []) {a : ℝ} (ha : 0 < a)
    (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x => holderMoment J.length (g x)) μ) {t : ℝ} (ht : a ≤ t) :
    μ (rectangles J t g) ≤ ENNReal.ofReal (weakConstant a J.length / t *
      ∫ x in {y | t / 2 ^ J.length < g y}, holderMoment J.length (g x) ∂μ) := by
  rw [measure_rectangles]
  refine iSup_le fun n => ?_
  have hr := regular_cap hg hn n
  have hsub : rectangles J t (cap g n) ⊆ {x | t < composeMax J (cap g n) x} := by
    rintro x ⟨ms, hm, hx⟩
    exact hx.trans_le (Q_le_compose hJ hr hm x)
  rw [← ofReal_measureReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div, le_div_iff₀ (ha.trans_le ht), mul_comm (μ.real _)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (ha.le.trans ht)).trans ?_
  refine (weak_compose hJ hne ha hr ht).trans
    (mul_le_mul_of_nonneg_left ?_ (weakConstant_pos _ _).le)
  rw [← integral_indicator (measurableSet_lt measurable_const hg)]
  apply integral_mono (integrable_above hr.meas _ (hr.moment _).integrable)
    (integrable_above hg _ hi)
  exact above_moment_mono _ _ hr.nonneg (fun _ => min_le_left _ _)

/-- The rescaled form in §5. Here the constant depends only on the number
of directions, and the logarithm is taken at `g x / t`. -/
theorem weak_rectangles_scaled [IsFiniteMeasure μ] {J : List (X → X)}
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hne : J ≠ []) {t : ℝ} (ht : 0 < t)
    (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x => g x * logWeight (g x / t) ^ (J.length - 1)) μ) :
    μ (rectangles J t g) ≤ ENNReal.ofReal (weakConstant 1 J.length / t *
      ∫ x in {y | t / 2 ^ J.length < g y}, g x * logWeight (g x / t) ^ (J.length - 1) ∂μ) := by
  have hsub : rectangles J t g ⊆ rectangles J 1 (fun x => g x / t) := by
    rintro x ⟨ms, hm, hx⟩
    refine ⟨ms, hm, ?_⟩
    rwa [Q_div, lt_div_iff₀ ht, one_mul]
  have heq (x : X) : holderMoment J.length (g x / t) =
      t⁻¹ * (g x * logWeight (g x / t) ^ (J.length - 1)) := by
    unfold holderMoment logWeight
    rw [div_eq_inv_mul, mul_assoc]
  have hi' : Integrable (fun x => holderMoment J.length (g x / t)) μ := by
    simp_rw [heq]
    exact hi.const_mul _
  have hcut : {y | (1 : ℝ) / 2 ^ J.length < g y / t} = {y | t / 2 ^ J.length < g y} := by
    ext y
    simp only [Set.mem_ofPred_eq, lt_div_iff₀ ht, div_mul_eq_mul_div, one_mul]
  have h := weak_rectangles hJ hne zero_lt_one (hg.div_const t)
    (fun x => div_nonneg (hn x) ht.le) hi' le_rfl
  refine (measure_mono hsub).trans ?_
  simp_rw [div_one, hcut, heq, integral_const_mul, ← mul_assoc, ← div_eq_mul_inv] at h
  exact h

theorem holderFava_finite (μ : Measure X) [IsFiniteMeasure μ] : HolderFava μ := by
  intro J hne hJ t ht
  have hK := div_pos (weakConstant_pos t J.length) ht
  refine ⟨_, hK, ?_⟩
  intro g hg hn hi
  refine (weak_rectangles hJ hne ht hg hn hi le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (ae_of_all _ fun x => moment_nonneg _ (hn x))) hK.le

end ProductMax

/-- Fixed-threshold Fava inequality from the maximal ergodic theorem, by the
composition argument of §5. The directions need only preserve the measure. -/
theorem productMax_holderFava {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : HolderFava μ :=
  ProductMax.holderFava_finite μ

end Spatial
