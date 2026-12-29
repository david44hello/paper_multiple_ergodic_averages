-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.FaceAction
public import Spatial.Diagonal
public import Mathlib.Data.List.Forall2
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Spatial

universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- Build the lower-order system, and keep precisely the directions of
the requested spatial sublist. The dual representation is needed only
for the chosen input itself, at time zero. -/
theorem root_to_lift {i : Slot X} {j a : List (Slot X)}
    {ν : Measure (Corners (j ++ a).length X)} [IsProbabilityMeasure ν]
    {κ : Kernel X (Corners (j ++ a).length X)} [IsMarkovKernel κ]
    {f : X → ℂ} (hs : System μ (i :: (j ++ a))) (hb : Bdd (j ++ a))
    (hd : RatioCube μ i (j ++ a) ν κ) (hf : RootDual μ i.T ν κ f) :
    DualLift μ (dirs j) (⟨i.T,f⟩ :: (j ++ a)) a.length := by
  obtain ⟨K,h,hK,bK,hinv,hh,bh,hf⟩ := hf
  let b := lifted i (j ++ a) h
  have hlen : b.length = j.length + a.length := by simp [b]
  have ht := hd.term_eq_integral hs f K h hK bK hinv hh bh hf b (lifted_term i (j ++ a) h)
  obtain ⟨⟨π, hπ, hJoint, hDir⟩⟩ := lifted_rootData hs hd h
  have hroot : RootData μ ν (dirs j) (dirs (b.take j.length)) κ := by
    refine ⟨π, hπ, hJoint, ?_⟩
    have hdir := List.forall₂_take j.length hDir
    rw [show dirs (j ++ a) = dirs j ++ dirs a by simp [dirs],
        List.take_left' (show (dirs j).length = j.length by simp [dirs])] at hdir
    simpa only [dirs, List.map_take, b] using hdir
  refine ⟨Corners (j ++ a).length X, inferInstance, inferInstance, ν, inferInstance,
    b.take j.length, b.drop j.length, κ, inferInstance, K, ?_, ?_, ?_, ?_,
    ⟨hroot⟩, hK, bK, ?_⟩
  · simp [dirs,hlen]
  · simp [hlen]
  · rw [List.take_append_drop]
    exact lifted_system hs hd hh
  · rw [List.take_append_drop]
    exact lifted_bdd i hb bh
  · rw [List.take_append_drop]
    exact ht
end Spatial
