-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.SharpCount

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
namespace Spatial

namespace Sharp

theorem weight_summable (d : ℕ) : Summable (weight d) := by
  have hg := summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => (weight_pos d n).le) ?_
    ((summable_nat_add_iff 1).mpr hg)
  intro n
  unfold weight
  rw [inv_pow]
  exact mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by simp)))

/-- We normalize the positive dyadic atoms to total mass one. Thus the
remaining mass at zero in the construction of Section 5 is zero. -/
def normalizer (d : ℕ) : ℝ := (∑' n, weight d n)⁻¹

theorem normalizer_pos (d : ℕ) : 0 < normalizer d :=
  inv_pos.mpr <| (weight_summable d).tsum_pos (fun n => (weight_pos d n).le) 0 (weight_pos d 0)

theorem mass_sum (d : ℕ) :
    (∑' n, ENNReal.ofReal (normalizer d * weight d n)) = 1 := by
  have hpos := (weight_summable d).tsum_pos (fun n => (weight_pos d n).le) 0 (weight_pos d 0)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (normalizer_pos d).le (weight_pos d n).le)
    ((weight_summable d).mul_left (normalizer d)), tsum_mul_left,
    normalizer, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

end Sharp

open Sharp

/-- The single-site distribution in the sharpness example. -/
def sharpLaw (d : ℕ) : Measure ℝ :=
  Measure.sum fun n : ℕ =>
    ENNReal.ofReal (normalizer d * weight d n) • Measure.dirac ((2 : ℝ) ^ (n + 1))

instance (d : ℕ) : IsProbabilityMeasure (sharpLaw d) where
  measure_univ := by
    simp [sharpLaw, mass_sum]

theorem sharpLaw_atom (d n : ℕ) :
    sharpLaw d {(2 : ℝ) ^ (n + 1)} = ENNReal.ofReal (normalizer d * weight d n) := by
  rw [sharpLaw, Measure.sum_apply_of_countable, tsum_eq_single n]
  · simp
  intro m hmn
  have hne : (2 : ℝ) ^ (m + 1) ≠ 2 ^ (n + 1) :=
    (pow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective.ne
      (by omega : m + 1 ≠ n + 1)
  simp [hne]

theorem sharpLaw_support (d : ℕ) :
    ∀ᵐ y ∂sharpLaw d, ∃ n : ℕ, y = (2 : ℝ) ^ (n + 1) := by
  refine Measure.ae_sum_iff.mpr fun n => Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq]
  exact ⟨n, rfl⟩

/-- The full two-sided field, with the coordinate maps as random variables. -/
abbrev SharpSpace (d : ℕ) := (Fin d → ℤ) → ℝ

def sharpMeasure (d : ℕ) : Measure (SharpSpace d) :=
  Measure.infinitePi (fun _ : Fin d → ℤ => sharpLaw d)

instance (d : ℕ) : IsProbabilityMeasure (sharpMeasure d) := by
  unfold sharpMeasure
  infer_instance

theorem sharp_eval {d : ℕ} (v : Fin d → ℤ) :
    MeasurePreserving (fun x : SharpSpace d => x v) (sharpMeasure d) (sharpLaw d) :=
  measurePreserving_eval_infinitePi (fun _ : Fin d → ℤ => sharpLaw d) v

theorem sharp_independent (d : ℕ) :
    iIndepFun (fun v (x : SharpSpace d) => x v) (sharpMeasure d) :=
  iIndepFun_infinitePi (P := fun _ : Fin d → ℤ => sharpLaw d)
    (X := fun _ y => y) (fun _ => measurable_id)

theorem sharp_nonneg (d : ℕ) :
    ∀ᵐ x ∂sharpMeasure d, ∀ v, 0 ≤ x v := by
  refine ae_all_iff.mpr fun v => (sharp_eval v).quasiMeasurePreserving.ae ?_
  filter_upwards [sharpLaw_support d] with y hy
  obtain ⟨n, rfl⟩ := hy
  positivity

end Spatial
