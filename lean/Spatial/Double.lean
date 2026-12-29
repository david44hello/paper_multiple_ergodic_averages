-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.Means

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace Spatial
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {s : ℕ} {y : ℕ → List ℕ → X → ℝ} {F : ℕ → X → ℝ}

-- Keep the probability-space and measurability assumptions in the interface.
-- The given a.e. comparisons suffice for arbitrary μ, without integrating y.
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- Take a subsequence of the bounds converging to zero almost everywhere.
On the common full-measure set we may choose the auxiliary length after fixing
the point and the tolerance. -/
theorem ae_joint_of_integral_bounds
    (hym : ∀ N ms, Measurable (y N ms)) (hy : ∀ N ms x, 0 ≤ y N ms x)
    (hFm : ∀ H, Measurable (F H)) (hF : ∀ H x, 0 ≤ F H x)
    (hFi : ∀ H, Integrable (F H) μ)
    (hint : Tendsto (fun H => ∫ x, F H x ∂μ) atTop (𝓝 0))
    (hbound : ∀ H : ℕ, 0 < H → ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε →
      ∃ R : ℕ, ∀ N ≥ R, ∀ ms, Sides s R ms → y N ms x ≤ F H x + ε) :
    ∀ᵐ x ∂μ, Joint s (fun N ms => y N ms x) := by
  have hnorm (H : ℕ) : eLpNorm (F H) 1 μ = ENNReal.ofReal (∫ x, F H x ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hFm H).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hFi H)]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hF H _)]
  have hlim : TendstoInMeasure μ F atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    simpa only [sub_zero, hnorm, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hint
  obtain ⟨φ, hφ, hsub⟩ := hlim.exists_seq_tendsto_ae
  have hall := ae_all_iff.mpr fun H => ae_all_iff.mpr (hbound H)
  filter_upwards [hsub, hall] with x hx hb
  intro ε hε
  obtain ⟨k, hk, hsmall⟩ := ((hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)).and
    (hx.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨R, hR⟩ := hb (φ k) hk (ε / 2) (half_pos hε)
  refine ⟨R, fun N hN ms hms => ?_⟩
  rw [abs_of_nonneg (hy N ms x)]
  exact (hR N hN ms hms).trans_lt
    ((add_lt_add_of_lt_of_le hsmall le_rfl).trans_eq (add_halves ε))

/-- Apply the integral criterion to the squares with tolerance `ε ^ 2`. -/
theorem ae_joint_of_sq_integral_bounds
    (hym : ∀ N ms, Measurable (y N ms)) (hy : ∀ N ms x, 0 ≤ y N ms x)
    (hFm : ∀ H, Measurable (F H)) (hF : ∀ H x, 0 ≤ F H x)
    (hFi : ∀ H, Integrable (F H) μ)
    (hint : Tendsto (fun H => ∫ x, F H x ∂μ) atTop (𝓝 0))
    (hbound : ∀ H : ℕ, 0 < H → ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε →
      ∃ R : ℕ, ∀ N ≥ R, ∀ ms, Sides s R ms → (y N ms x) ^ 2 ≤ F H x + ε) :
    ∀ᵐ x ∂μ, Joint s (fun N ms => y N ms x) := by
  have hsq := ae_joint_of_integral_bounds (y := fun N ms x => (y N ms x) ^ 2)
    (fun N ms => (hym N ms).pow_const 2) (fun _ _ _ => sq_nonneg _) hFm hF hFi hint hbound
  filter_upwards [hsq] with x hx
  intro ε hε
  obtain ⟨R, hR⟩ := hx (ε ^ 2) (pow_pos hε 2)
  refine ⟨R, fun N hN ms hms => ?_⟩
  rw [abs_of_nonneg (hy N ms x)]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((le_abs_self _).trans_lt (hR N hN ms hms))

end Spatial
