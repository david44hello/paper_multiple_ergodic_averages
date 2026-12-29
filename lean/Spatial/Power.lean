-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

/-- Jensen's inequality transfers Cesàro convergence at any positive
integer power back to the first moment. -/
theorem firstMoment_vanish (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (p : ℕ) (_hp : 0 < p)
    (h : Tendsto (fun H : ℕ => (H : ℝ)⁻¹ * ∑ n ∈ Finset.range H, b (n+1)^p) atTop (𝓝 0)) :
    Tendsto (fun H : ℕ => (H : ℝ)⁻¹ * ∑ n ∈ Finset.range H, b (n+1)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds (pow_pos hε p))]
    with H hH hsmall
  have hn : 0 ≤ (H : ℝ)⁻¹ * ∑ n ∈ Finset.range H, b (n+1) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => hb _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  have hj := Real.pow_arith_mean_le_arith_mean_pow (Finset.range H)
    (fun _ => (H : ℝ)⁻¹) (fun n => b (n+1)) (fun _ _ => by positivity)
    (by simp [nsmul_eq_mul, hH.ne']) (fun _ _ => hb _) p
  simp only [← Finset.mul_sum] at hj
  by_contra! hle
  exact (not_le.mpr hsmall) ((pow_le_pow_left₀ hε.le hle p).trans hj)

end Spatial
