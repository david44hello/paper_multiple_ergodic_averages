-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Assertions
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

universe u
theorem pair_pointwise (pair : PairInput.{u}) : Pointwise.{u} 2 := by
  intro X _ μ _ a ha hs hb
  obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp ha
  obtain ⟨D,hD⟩ := hb
  have hi := hs.1 i (by simp)
  have hj := hs.1 j (by simp)
  have hf : MemLp i.f ∞ μ := MemLp.of_bound hi.2.aestronglyMeasurable D
    (Eventually.of_forall (hD i (by simp)))
  have hg : MemLp j.f ∞ μ := MemLp.of_bound hj.2.aestronglyMeasurable D
    (Eventually.of_forall (hD j (by simp)))
  simpa only [A, term, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
    pair μ i.T j.T hi.1 hj.1 (hs.2 _ (by simp) _ (by simp)) i.f j.f hi.2 hj.2 hf hg

end Spatial
