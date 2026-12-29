-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

/-- Choose a measurable representative of an Lᵖ limit. Both the bounded
and the unbounded convergence arguments use this choice. -/
theorem norm_representative {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (v : Lp ℂ p μ) :
    ∃ L : X → ℂ, Measurable L ∧ (⇑v : X → ℂ) =ᵐ[μ] L ∧ MemLp L p μ := by
  have hv_asm : AEStronglyMeasurable (⇑v) μ := (Lp.memLp v).aestronglyMeasurable
  let L : X → ℂ := hv_asm.mk (⇑v)
  have hL_meas : Measurable L := hv_asm.stronglyMeasurable_mk.measurable
  have hL_ae : (⇑v : X → ℂ) =ᵐ[μ] L := hv_asm.ae_eq_mk
  have hL_mem : MemLp L p μ := (memLp_congr_ae hL_ae).mp (Lp.memLp v)
  exact ⟨L, hL_meas, hL_ae, hL_mem⟩

end Spatial
