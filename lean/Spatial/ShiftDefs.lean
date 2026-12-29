-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.Sharp

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
namespace Spatial
variable {d : ℕ}

/-- Positive spatial shift. Its inverse uses the negative unit vector. -/
def sharpShift (j : Fin d) : SharpSpace d ≃ᵐ SharpSpace d where
  toFun x v := x (v + Pi.single j 1)
  invFun x v := x (v - Pi.single j 1)
  left_inv x := by funext v; simp
  right_inv x := by funext v; simp
  measurable_toFun := Measurable.of_eval fun _ => measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ => measurable_pi_apply _

theorem sharpShift_apply (j : Fin d) (x : SharpSpace d) (v : Fin d → ℤ) :
    sharpShift j x v = x (v + Pi.single j 1) := rfl

theorem sharpShift_symm_apply (j : Fin d) (x : SharpSpace d) (v : Fin d → ℤ) :
    (sharpShift j).symm x v = x (v - Pi.single j 1) := rfl

theorem sharpShift_iterate (j : Fin d) (n : ℕ) (x : SharpSpace d) (v : Fin d → ℤ) :
    (sharpShift j)^[n] x v = x (v + Pi.single j (n : ℤ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, sharpShift_apply, add_assoc,
      Nat.cast_succ, Pi.single_add]

theorem sharpShift_preserving (j : Fin d) :
    MeasurePreserving (sharpShift j) (sharpMeasure d) (sharpMeasure d) := by
  refine ⟨(sharpShift j).measurable, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Fin d → ℤ => sharpLaw d)
    (f := fun v => v + Pi.single j 1) (fun _ _ h => add_right_cancel h)

theorem sharpShift_commute (j k : Fin d) : Function.Commute (sharpShift j) (sharpShift k) := by
  intro x
  funext v
  simp only [sharpShift_apply, add_right_comm v (Pi.single j 1) (Pi.single k 1)]

def sharpMean (d : ℕ) : ℝ := ∫ y, y ∂sharpLaw d

def sharpLimit (d : ℕ) : SharpSpace d → ℂ := fun _ => (sharpMean d : ℂ)

def sharpOne (j : Fin d) : Slot (SharpSpace d) := ⟨sharpShift j, fun _ => 1⟩

def sharpId (d : ℕ) : Slot (SharpSpace d) := ⟨MeasurableEquiv.refl _, fun _ => 1⟩

/-- The directions j ≠ 0 are always in J. -/
def sharpTail (d : ℕ) : List (Slot (SharpSpace d)) := (List.finRange d).tail.map sharpOne

def sharpIndices (d : ℕ) (inside : Bool) : List (Fin d) :=
  if inside then List.finRange d else (List.finRange d).tail

/-- The unique input that reads a coordinate, always shifted in direction zero. -/
def sharpMain (d : ℕ) [NeZero d] : Slot (SharpSpace d) :=
  ⟨sharpShift 0, fun x => (x 0 : ℂ)⟩

def sharpJ (d : ℕ) [NeZero d] (inside : Bool) : List (Slot (SharpSpace d)) :=
  if inside then sharpMain d :: sharpTail d else sharpTail d

/-- When the distinguished slot is outside J, it is the first of the r
remaining slots. This case uses r ≥ 1 to obtain the prescribed length. -/
def sharpRest (d : ℕ) [NeZero d] (inside : Bool) (r : ℕ) : List (Slot (SharpSpace d)) :=
  if inside then List.replicate r (sharpId d)
  else sharpMain d :: List.replicate (r - 1) (sharpId d)

def sharpSlots (d : ℕ) [NeZero d] (inside : Bool) (r : ℕ) : List (Slot (SharpSpace d)) :=
  sharpJ d inside ++ sharpRest d inside r

theorem sharp_dirs (d : ℕ) [NeZero d] (inside : Bool) :
    dirs (sharpJ d inside) = (sharpIndices d inside).map (fun j => ⇑(sharpShift j)) := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    cases inside <;>
      simp [dirs, sharpJ, sharpMain, sharpTail, sharpIndices, sharpOne, List.finRange_succ,
        Function.comp_def]

variable [NeZero d]

theorem sharp_term (inside : Bool) (r n : ℕ) (x : SharpSpace d) :
    term (sharpSlots d inside r) n x = ((sharpShift (0 : Fin d))^[n] x 0 : ℂ) := by
  have htail : term (sharpTail d) n x = 1 := by
    unfold term sharpTail
    rw [List.map_map]
    exact List.prod_eq_one (by simp [sharpOne, Function.comp_def])
  unfold term at htail ⊢
  cases inside <;> simp [sharpSlots, sharpJ, sharpRest, htail, sharpMain, sharpId,
    List.map_replicate, List.prod_replicate]

theorem sharp_A (inside : Bool) (r N : ℕ) (x : SharpSpace d) :
    A (sharpSlots d inside r) N x =
      (avg (sharpShift (0 : Fin d)) N (fun y => y 0) x : ℂ) := by
  simp [A, sharp_term, avg]

end Spatial
