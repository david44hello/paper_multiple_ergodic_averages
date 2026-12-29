-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Limit
public import Spatial.RealReduction
public import Spatial.Center
public import Spatial.Defs.Lift
public import Spatial.Approx
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

universe u
variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s r : ℕ}

theorem bdd_perm {a b : List (Slot X)} (h : a.Perm b) (hb : Bdd a) : Bdd b := by
  obtain ⟨D,hD⟩ := hb
  exact ⟨D,fun i hi => hD i (h.mem_iff.mpr hi)⟩

theorem Stage.extra (ih : Stage.{u} s (r+1)) (hB : ScalarBirkhoff μ)
    (j a : List (Slot X)) (hj : j.length = s+1) (ha : a.length = r)
    (hs : System μ (j ++ a)) (hb : Bdd (j ++ a)) :
    SpatialCauchy μ (dirs j) (A (j ++ a)) := by
  cases j with
  | nil => simp at hj
  | cons i j =>
    have perm : ((i :: j) ++ a).Perm (j ++ i :: a) := List.perm_middle.symm
    have h := ih μ j (i :: a) (Nat.succ.inj hj) (by simp [ha])
      (system_perm perm hs) (bdd_perm perm hb)
    rw [← perm_A perm] at h
    have hsub : j ⊆ ((i :: j) ++ a) := fun _ h₁ =>
      List.mem_append_left _ (List.mem_cons_of_mem _ h₁)
    exact h.extra hB (hs.1 i (List.mem_append_left _ List.mem_cons_self)).1
      (Means.mp (Means.subsys hs hsub)) hs hb

theorem Stage.gram_entry (ih : Stage.{u} s (r+1))
    {j i : Slot X} {js a : List (Slot X)} (hjs : js.length = s) (ha : a.length = r)
    (hs : System μ (j :: i :: (js ++ a)))
    (hb : ∀ l ∈ j :: i :: (js ++ a), ∀ x, ‖l.f x‖ ≤ 1)
    (m n : ℕ) :
    SpatialCauchy μ (dirs js) (A (gram j (i :: (js ++ a)) m n)) := by
  have perm : (gram j (i :: (js ++ a)) m n).Perm
      (gram j js m n ++ gram j (i :: a) m n) := by
    simpa only [gram,List.map_append] using
      (List.perm_middle (a := i) (l₁ := js) (l₂ := a)).symm.map (gramSlot j m n)
  have hb' : Bdd (gram j (i :: (js ++ a)) m n) := ⟨1,gram_unit hb m n⟩
  have h := ih μ (gram j js m n) (gram j (i :: a) m n) (by rw [gram_length,hjs]) (by simp [ha])
      (system_perm perm (gram_system hs m n)) (bdd_perm perm hb')
  rwa [dirs_gram, ← perm_A perm] at h

end Spatial
