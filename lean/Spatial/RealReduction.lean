-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Algebra
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem system_perm {a b : List (Slot X)} (h : a.Perm b) (hs : System μ a) : System μ b :=
  Means.subsys hs (fun _ hb => h.mem_iff.mpr hb)

theorem system_change {i : Slot X} {a : List (Slot X)}
    (hs : System μ (i :: a)) {f : X → ℂ} (hf : Measurable f) :
    System μ (⟨i.T,f⟩ :: a) := by
  constructor
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨(hs.1 _ List.mem_cons_self).1, hf⟩
    exact hs.1 _ (List.mem_cons_of_mem i hk)
  · intro k hk l hl
    rcases List.mem_cons.mp hk with rfl | hk <;> rcases List.mem_cons.mp hl with rfl | hl
    · exact Function.Commute.refl _
    · exact hs.2 i List.mem_cons_self l (List.mem_cons_of_mem _ hl)
    · exact hs.2 k (List.mem_cons_of_mem _ hk) i List.mem_cons_self
    · exact hs.2 k (List.mem_cons_of_mem _ hk) l (List.mem_cons_of_mem _ hl)

private theorem reduce_tail (s k : ℕ)
    (hyp : ∀ a : List (Slot X), a.length = k → System μ a →
      (∀ i ∈ a, RealUnit i.f) → SpatialCauchy μ (dirs (a.take s)) (A a))
    (pre rest : List (Slot X)) (hlen : (pre ++ rest).length = k)
    (hs : System μ (pre ++ rest)) (hp : ∀ i ∈ pre, RealUnit i.f) (hb : Bdd rest) :
    SpatialCauchy μ (dirs ((pre ++ rest).take s)) (A (pre ++ rest)) := by
  induction rest generalizing pre with
  | nil =>
    exact hyp _ hlen hs (by simpa using hp)
  | cons i rest ih =>
    have hsys := system_perm List.perm_middle hs
    obtain ⟨D,hD⟩ := hb
    rw [perm_A List.perm_middle]
    apply goodSlot_iff.mp
    refine mem_of_real_unit _ i.f (hsys.1 i List.mem_cons_self).2 (hD i List.mem_cons_self) ?_
    intro f hf hu
    let l : Slot X := ⟨i.T, f⟩
    have hsf : System μ (pre ++ l :: rest) :=
      system_perm List.perm_middle.symm (system_change hsys hf)
    have good := ih (pre ++ [l]) (by simpa using hlen)
      (by simpa using hsf)
      (by
        intro z hz
        rcases List.mem_append.mp hz with h | h
        · exact hp z h
        · obtain rfl := List.mem_singleton.mp h
          exact hu)
      ⟨D, fun z hz => hD z (List.mem_cons_of_mem _ hz)⟩
    simp only [List.append_assoc, List.singleton_append] at good
    rw [perm_A List.perm_middle] at good
    rw [goodSlot_iff]
    simpa only [dirs, List.map_take, List.map_append, List.map_cons, l] using good

/-- A reference stated for real functions bounded by one suffices, by
linearity in each slot and splitting the real and imaginary parts. -/
theorem reduce_to_real (s r : ℕ)
    (hyp : ∀ j a : List (Slot X), j.length = s → a.length = r → System μ (j ++ a) →
      (∀ i ∈ j ++ a, RealUnit i.f) → SpatialCauchy μ (dirs j) (A (j ++ a)))
    (j a : List (Slot X)) (hj : j.length = s) (ha : a.length = r)
    (hs : System μ (j ++ a)) (hb : Bdd (j ++ a)) :
    SpatialCauchy μ (dirs j) (A (j ++ a)) := by
  have H : ∀ l : List (Slot X), l.length = s+r → System μ l →
      (∀ i ∈ l, RealUnit i.f) → SpatialCauchy μ (dirs (l.take s)) (A l) := by
    intro l hl hsys hu
    have h := hyp (l.take s) (l.drop s) (by simp [hl]) (by simp [hl])
      (by simpa using hsys) (by simpa using hu)
    simpa using h
  have h := reduce_tail s (s+r) H [] (j ++ a) (by simp [hj,ha]) hs (by simp) hb
  simpa only [List.nil_append, List.take_left' hj] using h

end Spatial
