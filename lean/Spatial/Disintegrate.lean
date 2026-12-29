-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.Defs.Lift

/-!
# Equivariance of conditional measures under spatial shifts

In §4.1 each cube transformation projects to a transformation of the root.
Uniqueness of disintegration gives the required transport of the conditional
measures, one spatial direction at a time.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Spatial

set_option autoImplicit false

universe u v
variable {X : Type u} [MeasurableSpace X] {Y : Type v} [MeasurableSpace Y]

variable {μ : Measure X} {ν : Measure Y} {J : List (X → X)} {V : List (Y → Y)}
    {κ : Kernel X Y}

/-- Sampling at the transformed root and recording that root recovers the
original joint law by a change of variables in the outer integral. -/
private theorem map_root_compProd_comap [SFinite μ] [IsSFiniteKernel κ]
    {T : X → X} (hT : MeasurePreserving T μ μ) :
    (μ ⊗ₘ κ.comap T hT.measurable).map (Prod.map T id) = μ ⊗ₘ κ := by
  have hm : Measurable (Prod.map T (id : Y → Y)) := hT.measurable.prodMap measurable_id
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
  exact hT.lintegral_comp (Kernel.measurable_kernel_prodMk_left (κ := κ) hs)

theorem RootData.map_eq [IsFiniteMeasure μ]
    [MeasurableSpace.CountableOrCountablyGenerated X Y] [IsFiniteKernel κ]
    (d : RootData μ ν J V κ) {T : X → X} {U : Y → Y}
    (hT : MeasurePreserving T μ μ) (hU : MeasurePreserving U ν ν)
    (hinj : MeasurableEmbedding T) (hproj : d.π ∘ U = T ∘ d.π) :
    ∀ᵐ x ∂μ, Measure.map U (κ x) = κ (T x) := by
  have hinv : (μ ⊗ₘ κ).map (Prod.map T U) = μ ⊗ₘ κ := by
    rw [d.joint, Measure.map_map (hT.measurable.prodMap hU.measurable) (d.hπ.prodMk measurable_id')]
    calc
      _ = ν.map ((fun y => (d.π y, y)) ∘ U) := by
        congr 1
        funext y
        exact Prod.ext (congrFun hproj y).symm rfl
      _ = _ := by rw [← Measure.map_map (d.hπ.prodMk measurable_id') hU.measurable, hU.map_eq]
  -- Compare the two laws after applying T to their first coordinates.
  have h : μ ⊗ₘ κ.map U = μ ⊗ₘ κ.comap T hT.measurable := by
    apply (hinj.prodMap MeasurableEmbedding.id).map_injective
    rw [map_root_compProd_comap hT, Measure.compProd_map hU.measurable,
      Measure.map_map (hT.measurable.prodMap measurable_id) (measurable_id.prodMap hU.measurable)]
    exact hinv
  filter_upwards [Kernel.ae_eq_of_compProd_eq h] with x hx
  simpa only [Kernel.map_apply _ hU.measurable, Kernel.comap_apply] using hx

/-- A Markov disintegration supplies the null-set and spatial transport
properties used in the transfer argument. Standard Borel Y suffices for
the countability condition in the uniqueness theorem. -/
theorem RootData.fibres [IsFiniteMeasure μ] [MeasurableSpace.CountableOrCountablyGenerated X Y]
    [IsMarkovKernel κ] (d : RootData μ ν J V κ) :
    Fibres μ ν J V (fun x => κ x) where
  prob x := inferInstance
  null p hp := by
    have hs : MeasurePreserving Prod.snd (μ ⊗ₘ κ) ν := by
      refine ⟨measurable_snd, ?_⟩
      rw [d.joint, Measure.map_map measurable_snd (d.hπ.prodMk measurable_id')]
      exact Measure.map_id
    exact Measure.ae_ae_of_ae_compProd (p := fun z => p z.2) (hs.quasiMeasurePreserving.ae hp)
  equiv := by
    refine d.directions.imp ?_
    rintro T U ⟨hT, hU, ⟨e, rfl⟩, hproj⟩
    exact ⟨hT, hU.measurable, d.map_eq hT hU e.measurableEmbedding hproj⟩

end Spatial
