-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.ProductMaxBase

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial
namespace ProductMax
variable {X : Type*}

def logWeight (z : ℝ) : ℝ := 1 + max (Real.log z) 0

lemma logWeight_pos (z : ℝ) : 0 < logWeight z :=
  add_pos_of_pos_of_nonneg zero_lt_one (le_max_right _ _)

/-- Constant in the count of dyadic scales starting at any level at least `b`. -/
def countFactor (b : ℝ) : ℝ := (1 + |Real.log b| + Real.log 2) / Real.log 2

lemma countFactor_pos (b : ℝ) : 0 < countFactor b := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold countFactor
  positivity

lemma dyadic_index {b z : ℝ} (hb : 0 < b) {n : ℕ} (hn : b * 2 ^ n < z) :
    (n : ℝ) + 1 ≤ countFactor b * logWeight z := by
  have hl := Real.log_le_log (by positivity) hn.le
  rw [Real.log_mul hb.ne' (by positivity), Real.log_pow] at hl
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 ≤ max (Real.log z) 0 := le_max_right _ _
  have hextra := mul_nonneg (add_nonneg (abs_nonneg (Real.log b)) h2.le) hp
  rw [countFactor, div_mul_eq_mul_div, le_div_iff₀ h2, logWeight]
  linarith only [hl, hextra, neg_le_abs (Real.log b), le_max_left (Real.log z) 0]

/-- Bound a finite sum of nested indicators by counting the scales that reach `z`.
The estimate is uniform in the number of terms and keeps the first cutoff. -/
lemma dyadic_count {b t z c : ℝ} (hb : 0 < b) (ht : b ≤ t) (hc : 0 ≤ c) (N : ℕ) :
    (∑ j ∈ Finset.range N, if t * 2 ^ j < z then c else 0) ≤
      countFactor b * (if t < z then c * logWeight z else 0) := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    apply mul_nonneg (countFactor_pos _).le
    split
    · exact mul_nonneg hc (logWeight_pos _).le
    · exact le_rfl
  | succ n ih =>
    by_cases hn : t * 2 ^ n < z
    · have htz : t < z :=
        lt_of_le_of_lt (le_mul_of_one_le_right (hb.trans_le ht).le
          (one_le_pow₀ (by norm_num))) hn
      have hidx := dyadic_index hb
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (by positivity)) hn)
      rw [ite_eq_left htz]
      calc
        _ ≤ ∑ _j ∈ Finset.range (n + 1), c := by
          apply Finset.sum_le_sum
          intro j _
          split
          · exact le_rfl
          · exact hc
        _ = ((n : ℝ) + 1) * c := by simp
        _ ≤ countFactor b * logWeight z * c := mul_le_mul_of_nonneg_right hidx hc
        _ = _ := by ring
    · rw [Finset.sum_range_succ, ite_eq_right hn, add_zero]
      exact ih

/-- The term at the last crossed scale alone covers the value of `z`. -/
lemma dyadic_cover {t z : ℝ} (ht : 0 < t) (N : ℕ) (hz : z ≤ t * 2 ^ N) :
    (if t < z then z else 0) ≤
      ∑ j ∈ Finset.range N, if t * 2 ^ j < z then 2 * (t * 2 ^ j) else 0 := by
  induction N with
  | zero =>
    simp only [pow_zero, mul_one] at hz
    simp [not_lt.mpr hz]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hn : t * 2 ^ n < z
    · rw [ite_eq_left hn]
      have htz : t < z :=
        lt_of_le_of_lt (le_mul_of_one_le_right ht.le (one_le_pow₀ (by norm_num))) hn
      rw [ite_eq_left htz]
      refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ => ?_) ?_
      · split <;> positivity
      · rw [pow_succ] at hz
        linarith
    · rw [ite_eq_right hn, add_zero]
      exact ih (le_of_not_gt hn)

variable [MeasurableSpace X] {μ : Measure X} {g h w : X → ℝ}

/-- A discrete upper bound for a tail integral. The bound on `h` is used only
to stop the dyadic sum and does not enter any final constant. -/
lemma dyadic_tail [IsFiniteMeasure μ] (hh : Regular h) {t : ℝ} (ht : 0 < t) :
    ∃ N : ℕ, (∫ x, above h t h x ∂μ) ≤
      ∑ j ∈ Finset.range N, 2 * ((t * 2 ^ j) * μ.real {x | t * 2 ^ j < h x}) := by
  obtain ⟨B, _, hB⟩ := hh.bound
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (B / t) (show (1 : ℝ) < 2 by norm_num)
  have hBN : B ≤ t * 2 ^ N := by rw [mul_comm]; exact ((div_lt_iff₀ ht).mp hN).le
  let F (j : ℕ) := above h (t * 2 ^ j) (fun _ => 2 * (t * 2 ^ j))
  have hi (j : ℕ) : Integrable (F j) μ :=
    integrable_above hh.meas _ (integrable_const _)
  refine ⟨N, ?_⟩
  calc
    _ ≤ ∫ x, ∑ j ∈ Finset.range N, F j x ∂μ := by
      apply integral_mono (integrable_above hh.meas _ hh.integrable)
        (integrable_finsetSum _ (fun j _ => hi j))
      intro x
      simpa only [F, above_apply] using dyadic_cover ht N ((hB x).trans hBN)
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => hi j)]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [F, above]
      rw [integral_indicator_const _ (measurableSet_lt measurable_const hh.meas), smul_eq_mul]
      ring

/-- Sum the input sides of the weak estimates. The count of contributing
scales supplies precisely one additional logarithmic weight. -/
lemma dyadic_sum_integral (hg : Measurable g) (hw : ∀ x, 0 ≤ w x)
    (hi : Integrable w μ) (hi' : Integrable (fun x => w x * logWeight (g x)) μ)
    {b t : ℝ} (hb : 0 < b) (ht : b ≤ t) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∫ x, above g (t * 2 ^ j) w x ∂μ) ≤
      countFactor b * ∫ x, above g t (fun y => w y * logWeight (g y)) x ∂μ := by
  have hF (j : ℕ) : Integrable (above g (t * 2 ^ j) w) μ := integrable_above hg _ hi
  rw [← integral_finsetSum _ (fun j _ => hF j), ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ (fun j _ => hF j))
    ((integrable_above hg _ hi').const_mul _)
  intro x
  simpa only [above_apply] using dyadic_count (z := g x) hb ht (hw x) N

/-- Integrate a weak estimate valid uniformly above a fixed positive floor.
At `u = t * 2^j` the factor `u` from the cover cancels the weak denominator.
The remaining sum of input tails is controlled by `dyadic_sum_integral`. -/
lemma tail_of_weak [IsFiniteMeasure μ] (hh : Regular h) (hg : Measurable g)
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ)
    (hi' : Integrable (fun x => w x * logWeight (g x)) μ)
    {a B K : ℝ} (ha : 0 < a) (hB : 0 < B) (hK : 0 < K)
    (hweak : ∀ u : ℝ, a ≤ u →
      u * μ.real {x | u < h x} ≤ K * ∫ x, above g (u / B) w x ∂μ)
    {t : ℝ} (ht : a ≤ t) :
    (∫ x, above h t h x ∂μ) ≤ 2 * K * countFactor (a / B) *
      ∫ x, above g (t / B) (fun y => w y * logWeight (g y)) x ∂μ := by
  obtain ⟨N, hN⟩ := dyadic_tail (μ := μ) hh (ha.trans_le ht)
  refine hN.trans ?_
  calc
    _ ≤ 2 * K * ∑ j ∈ Finset.range N, ∫ x, above g (t / B * 2 ^ j) w x ∂μ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hu : a ≤ t * 2 ^ j :=
        ht.trans (le_mul_of_one_le_right (ha.le.trans ht) (one_le_pow₀ (by norm_num)))
      rw [mul_assoc (2 : ℝ) K, div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_left (hweak _ hu) (by norm_num)
    _ ≤ _ := by
      rw [mul_assoc (2 * K)]
      exact mul_le_mul_of_nonneg_left (dyadic_sum_integral hg hw hi hi' (div_pos ha hB)
        (div_le_div_of_nonneg_right ht hB.le) N) (by positivity)

end ProductMax
end Spatial
