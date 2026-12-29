-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.Disintegrate

/-!
# The diagonal change of variables on the ratio cube

In §4.1, following Paik and Shmalo §10.1, (17)–(18), we transport the
root representation to each time and multiply by the remaining inputs.
The list of cube slots is used only through its pointwise product formula.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace Spatial

set_option autoImplicit false

universe u v

/-- The joint law is supported on the graph of the root projection. -/
theorem RootData.ae_root_eq {X : Type u} [MeasurableSpace X] [MeasurableEq X]
    {Y : Type v} [MeasurableSpace Y] {μ : Measure X} [SFinite μ] {ν : Measure Y}
    {J : List (X → X)} {V : List (Y → Y)} {κ : Kernel X Y} [IsSFiniteKernel κ]
    (d : RootData μ ν J V κ) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, d.π y = x := by
  apply Measure.ae_ae_of_ae_compProd (p := fun w => d.π w.2 = w.1)
  rw [d.joint]
  refine (ae_map_iff (d.hπ.prodMk measurable_id').aemeasurable
    (measurableSet_eq_fun (d.hπ.comp measurable_snd) measurable_fst)).mpr ?_
  exact Eventually.of_forall fun _ => rfl

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {i : Slot X} {b : List (Slot X)}
    {ν : Measure (Corners b.length X)} {κ : Kernel X (Corners b.length X)}
    [IsMarkovKernel κ]

/-- Each diagonal iterate sends the conditional measure at the root to
the conditional measure at the iterated root. -/
theorem RatioCube.map_diag_iterate (hd : RatioCube μ i b ν κ)
    (hT : MeasurePreserving i.T μ μ) (n : ℕ) :
    ∀ᵐ x ∂μ, Measure.map (diagMap i.T)^[n] (κ x) = κ (i.T^[n] x) := by
  let d : RootData μ ν [] [] κ := ⟨root, measurable_pi_apply _, hd.joint, .nil⟩
  have hproj : Function.Semiconj d.π (diagMap i.T) i.T := fun _ => rfl
  exact d.map_eq (hT.iterate n) (hd.diag.iterate n)
    ((hT.measurable.iterate n).measurableEmbedding (i.T.injective.iterate n))
    (funext (hproj.iterate_right n))

/-- The single-time identity from the root dual representation holds for
all natural times on one conull set. The bound arguments match `RootDual`.
Only measurability is needed for the change of variables. -/
theorem RatioCube.term_eq_integral [IsProbabilityMeasure ν]
    (hd : RatioCube μ i b ν κ) (hs : System μ (i :: b))
    (f : X → ℂ) (K : Corners b.length X → ℂ) (h : Nonroot b.length → X → ℂ)
    (hK : Measurable K) (_bK : ∃ D : ℝ, ∀ z, ‖K z‖ ≤ D)
    (hinv : ∀ᵐ z ∂ν, K (diagMap i.T z) = K z)
    (hh : ∀ e, Measurable (h e)) (_bh : ∃ D : ℝ, ∀ e x, ‖h e x‖ ≤ D)
    (hf : ∀ᵐ x ∂μ, f x = ∫ z, K z * vertexProd h z ∂κ x)
    (c : List (Slot (Corners b.length X)))
    (hprod : ∀ n z, term c n z = term b n (root z) * vertexProd h ((diagMap i.T)^[n] z)) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, term (⟨i.T, f⟩ :: b) n x = ∫ z, K z * term c n z ∂κ x := by
  let d : RootData μ ν [] [] κ := ⟨root, measurable_pi_apply _, hd.joint, .nil⟩
  have hT := (hs.1 i List.mem_cons_self).1
  have hm : Measurable (vertexProd h) := by
    unfold vertexProd
    exact Finset.measurable_prod _ fun e _ => (hh e).comp (measurable_pi_apply e.val)
  have hinv_iter (n : ℕ) : ∀ᵐ z ∂ν, K ((diagMap i.T)^[n] z) = K z := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [hinv, hd.diag.quasiMeasurePreserving.ae ih] with z hz hzi
      exact hzi.trans hz
  refine ae_all_iff.mpr fun n => ?_
  filter_upwards [(hT.iterate n).quasiMeasurePreserving.ae hf, hd.map_diag_iterate hT n,
    d.fibres.null _ (hinv_iter n), d.ae_root_eq] with x hfx hmap hKx hroot
  change f (i.T^[n] x) * term b n x = _
  rw [hfx, ← hmap, integral_map (f := fun z => K z * vertexProd h z)
    (hd.diag.iterate n).measurable.aemeasurable (hK.mul hm).aestronglyMeasurable,
    ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hKx, hroot] with z hz hzx
  change root z = x at hzx
  rw [hz, hprod n z, hzx, mul_assoc, mul_comm (vertexProd h _)]

end Spatial
