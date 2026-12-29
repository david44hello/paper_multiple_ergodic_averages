-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Induction
public import Spatial.Holder
public import Spatial.ProductMax
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

universe u
variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s r : ℕ}

/-- Obtain norm convergence at exactly the arity needed by the truncations. -/
theorem Stage.norm (h : Stage.{u} s r) : LimitAt μ (s+r) := by
  intro a ha hs hb
  have ht : (a.take s).length = s := by simp [ha]
  have hd : (a.drop s).length = r := by simp [ha]
  have hr := rect_of_stage h μ _ _ ht hd (by simpa) (by simpa)
  obtain ⟨L,hL,_⟩ := hr
  exact ⟨L,by simpa using hL⟩

theorem Stage.bounded (h : Stage.{u} s r) : HolderBounded μ s r := by
  intro j a hj ha hs hb L hL
  have hsub : j ⊆ j ++ a := fun _ h' => List.mem_append_left _ h'
  exact (h μ j a hj ha hs hb).result (Means.mp (Means.subsys hs hsub)) hb hL

theorem Stage.logarithmic (h : Stage.{u} s r) (j a : List (Slot X))
    (hj : j.length = s) (ha : a.length = r) (hs : System μ (j ++ a))
    (p : Fin (j ++ a).length → ℝ≥0∞) (hp : ∑ i, (p i).toReal⁻¹ ≤ 1)
    (hi : ∀ i, HolderLogInput μ (holderDim j.length i.val) (p i) ((j ++ a).get i).f) :
    ∃ L, NormLimit μ 1 (j ++ a) L ∧ Result μ (dirs j) (j ++ a) L := by
  subst s r
  exact holder_unbounded_log (productMax_holderFava μ) j a
    (by rw [List.length_append]; exact h.norm) h.bounded hs p hp hi

theorem Stage.strict (h : Stage.{u} s r) (j a : List (Slot X))
    (hj : j.length = s) (ha : a.length = r) (hs : System μ (j ++ a))
    (p : Fin (j ++ a).length → ℝ≥0∞) (hp : ∑ i, (p i).toReal⁻¹ < 1)
    (hi : ∀ i, 1 ≤ p i ∧ MemLp ((j ++ a).get i).f (p i) μ) :
    ∃ L, NormLimit μ 1 (j ++ a) L ∧ Result μ (dirs j) (j ++ a) L := by
  subst s r
  exact holder_unbounded_strict (productMax_holderFava μ) j a
    (by rw [List.length_append]; exact h.norm) h.bounded hs p hp hi

end Spatial
