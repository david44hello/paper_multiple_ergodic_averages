-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.SharpLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
namespace Spatial

namespace Sharp

/-- Multiplication by the value of the atom cancels its geometric weight. -/
private theorem weighted_moment (d n : ℕ) (α : ℝ) :
    (ENNReal.ofReal (normalizer d * weight d n)).toReal *
      ‖‖(2 : ℝ) ^ (n + 1)‖ * (1 + max (Real.log ‖(2 : ℝ) ^ (n + 1)‖) 0) ^ α‖ =
    normalizer d * ((1 + ((n : ℝ) + 1) * Real.log 2) ^ α / ((n : ℝ) + 1) ^ d) := by
  have hp : 1 ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
  rw [ENNReal.toReal_ofReal (mul_nonneg (normalizer_pos d).le (weight_pos d n).le),
    Real.norm_of_nonneg (zero_le_one.trans hp), max_eq_left (Real.log_nonneg hp),
    Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hp)
      (Real.rpow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hp)) _)),
    Real.log_pow, Nat.cast_add, Nat.cast_one]
  unfold weight
  field_simp

private theorem power_series_iff (p : ℝ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) ↔ p < -1 := by
  simpa using ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ p) 1).trans
    Real.summable_nat_rpow)

private theorem moment_series_iff {d : ℕ} (hd : 2 ≤ d) (α : ℝ) :
    Summable (fun n : ℕ => (1 + ((n : ℝ) + 1) * Real.log 2) ^ α / ((n : ℝ) + 1) ^ d) ↔
      α < (d : ℝ) - 1 := by
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro hs
    by_contra! hα
    have ha : 0 ≤ α := by linarith
    have hp : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (α - d)) := by
      apply (summable_mul_left_iff (Real.rpow_pos_of_pos hlog α).ne').mp
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
      rw [Real.rpow_sub (by positivity), Real.rpow_natCast, ← mul_div_assoc,
        ← Real.mul_rpow hlog.le (by positivity)]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
        (by rw [mul_comm]; exact le_add_of_nonneg_left zero_le_one) ha) (by positivity)
    have := (power_series_iff _).mp hp
    linarith
  · intro hα
    let β := max α 0
    have hβ : β < (d : ℝ) - 1 := max_lt hα (by linarith)
    have hs := (power_series_iff (β - d)).mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hs.mul_left ((2 : ℝ) ^ β))
    rw [Real.rpow_sub (by positivity), Real.rpow_natCast, ← mul_div_assoc,
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
      (le_max_left α 0)).trans ?_
    refine Real.rpow_le_rpow (by positivity) ?_ (le_max_right α 0)
    have hl : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n : ℝ) + 1)]

end Sharp

open Sharp

/-- The marginal has exactly the required range of logarithmic first moments. -/
theorem sharpLaw_moment_iff {d : ℕ} (hd : 2 ≤ d) (α : ℝ) :
    Integrable (fun y : ℝ => ‖y‖ * (1 + max (Real.log ‖y‖) 0) ^ α) (sharpLaw d) ↔
      α < (d : ℝ) - 1 := by
  rw [sharpLaw, integrable_sum_dirac_iff (fun _ => ENNReal.ofReal_ne_top)]
  simp_rw [weighted_moment]
  rw [summable_mul_left_iff (normalizer_pos d).ne', moment_series_iff hd]

theorem sharp_moment_iff {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℤ) (α : ℝ) :
    Integrable (fun x => ‖x v‖ * (1 + max (Real.log ‖x v‖) 0) ^ α) (sharpMeasure d) ↔
      α < (d : ℝ) - 1 := by
  have hm : Measurable (fun y : ℝ => ‖y‖ * (1 + max (Real.log ‖y‖) 0) ^ α) := by fun_prop
  exact ((sharp_eval v).integrable_comp hm.aestronglyMeasurable).trans (sharpLaw_moment_iff hd α)

theorem sharp_moment {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℤ)
    {α : ℝ} (hα : α < (d : ℝ) - 1) :
    Integrable (fun x => ‖x v‖ * (1 + max (Real.log ‖x v‖) 0) ^ α) (sharpMeasure d) :=
  (sharp_moment_iff hd v α).mpr hα

/-- Form convenient for the complex-valued input in a slot. -/
theorem sharp_complex_moment_iff {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℤ) (α : ℝ) :
    Integrable (fun x : SharpSpace d =>
      ‖(x v : ℂ)‖ * (1 + Real.posLog ‖(x v : ℂ)‖) ^ α) (sharpMeasure d) ↔
      α < (d : ℝ) - 1 := by
  simp only [Complex.norm_real, Real.posLog_apply, max_comm (0 : ℝ)]
  exact sharp_moment_iff hd v α

theorem sharpLaw_integrable {d : ℕ} (hd : 2 ≤ d) :
    Integrable (fun y => y) (sharpLaw d) := by
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  apply (integrable_norm_iff measurable_id.aestronglyMeasurable).mp
  simpa using (sharpLaw_moment_iff hd 0).mpr (by linarith)

theorem sharp_integrable {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℤ) :
    Integrable (fun x => x v) (sharpMeasure d) :=
  (sharp_eval v).integrable_comp_of_integrable (sharpLaw_integrable hd)

theorem sharp_integral_eq {d : ℕ} (v : Fin d → ℤ) :
    (∫ x, x v ∂sharpMeasure d) = ∫ y, y ∂sharpLaw d := by
  rw [← (sharp_eval v).map_eq]
  exact (integral_map (sharp_eval v).aemeasurable
    (f := fun y => y) measurable_id.aestronglyMeasurable).symm

end Spatial
