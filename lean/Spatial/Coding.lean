-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.Defs.Assertions

/-!
# Standard Borel reduction for spatial Cauchy convergence

Record each slot's input along all translates by words in the generators and
their inverses. Both indices are countable and live in the original universe.
The shifts permute the translate index, and reading the origin recovers the
original inputs. Only the readout needs a cutoff outside the image of the code.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace Spatial

universe u

/-- The spatial Cauchy assertion restricted to standard Borel spaces. -/
def StageSB (s r : ℕ) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (j a : List (Slot X)), j.length = s → a.length = r →
    System μ (j ++ a) → Bdd (j ++ a) →
    SpatialCauchy μ (dirs j) (A (j ++ a))

namespace Coding

variable {X : Type u} [MeasurableSpace X] {b : List (Slot X)} {μ : Measure X}

private abbrev Label (b : List (Slot X)) := {i : Slot X // i ∈ b}

private instance (b : List (Slot X)) : Countable (Label b) :=
  b.finite_toSet.countable.to_subtype

/-- Evaluate words in the generators and their inverses in order of application. -/
private def word : List (Label b × Bool) → X ≃ᵐ X
  | [] => MeasurableEquiv.refl X
  | (i, true) :: w => i.val.T.trans (word w)
  | (i, false) :: w => i.val.T.symm.trans (word w)

/-- Index by the resulting maps so that all relations between generators hold
on every configuration in the shift space. -/
private abbrev Move (b : List (Slot X)) := ↥(Set.range (word (b := b)))

private instance (b : List (Slot X)) : Countable (Move b) :=
  (Set.countable_range _).to_subtype

private abbrev State (b : List (Slot X)) : Type u := Move b → Label b → ℂ

private def origin (b : List (Slot X)) : Move b :=
  ⟨MeasurableEquiv.refl X, [], rfl⟩

/-- Precompose a move with the given generator. -/
private def step (i : Label b) : Move b ≃ Move b where
  toFun g := ⟨i.val.T.trans g.val, by
    obtain ⟨w, hw⟩ := g.property
    exact ⟨(i, true) :: w, congrArg (i.val.T.trans ·) hw⟩⟩
  invFun g := ⟨i.val.T.symm.trans g.val, by
    obtain ⟨w, hw⟩ := g.property
    exact ⟨(i, false) :: w, congrArg (i.val.T.symm.trans ·) hw⟩⟩
  left_inv g := by
    apply Subtype.ext
    apply MeasurableEquiv.ext
    funext x
    exact congrArg g.val (i.val.T.apply_symm_apply x)
  right_inv g := by
    apply Subtype.ext
    apply MeasurableEquiv.ext
    funext x
    exact congrArg g.val (i.val.T.symm_apply_apply x)

private def shift (i : Label b) : State b ≃ᵐ State b :=
  MeasurableEquiv.arrowCongr' (step i).symm (MeasurableEquiv.refl _)

private theorem shift_commute (hs : System μ b) (i k : Label b) :
    Function.Commute (shift i) (shift k) := by
  intro y
  funext g
  change y (step k (step i g)) = y (step i (step k g))
  apply congrArg y
  apply Subtype.ext
  apply MeasurableEquiv.ext
  funext x
  exact congrArg g.val (hs.2 i.val i.property k.val k.property x)

private def code (b : List (Slot X)) (x : X) : State b :=
  fun g i => i.val.f (g.val x)

private theorem measurable_code (hs : System μ b) : Measurable (code b) :=
  .of_eval fun g => .of_eval fun i => (hs.1 i.val i.property).2.comp g.val.measurable

private theorem equivariant (i : Label b) :
    Function.Semiconj (code b) i.val.T (shift i) :=
  fun _ => rfl

private theorem shift_preserving (hs : System μ b) (i : Label b) :
    MeasurePreserving (shift i) (μ.map (code b)) (μ.map (code b)) := by
  have hc := measurable_code hs
  refine ⟨(shift i).measurable, ?_⟩
  rw [Measure.map_map (shift i).measurable hc]
  change μ.map (code b ∘ i.val.T) = _
  rw [← Measure.map_map hc i.val.T.measurable, (hs.1 _ i.property).1.map_eq]

/-- Truncate the origin projection so the bound holds even off the image of `code`. -/
private def lift (D : ℝ) (i : Label b) : Slot (State b) :=
  ⟨shift i, fun y => if ‖y (origin b) i‖ ≤ D then y (origin b) i else 0⟩

private theorem system (hs : System μ b) (D : ℝ) (l : List (Label b)) :
    System (μ.map (code b)) (l.map (lift D)) := by
  constructor
  · intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    have hp : Measurable (fun y : State b => y (origin b) i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply (origin b))
    exact ⟨shift_preserving hs i,
      Measurable.ite (measurableSet_le hp.norm measurable_const) hp measurable_const⟩
  · intro z hz w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
    exact shift_commute hs i k

private theorem bounded (D : ℝ) (l : List (Label b)) : Bdd (l.map (lift D)) := by
  refine ⟨max D 0, ?_⟩
  intro z hz y
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  dsimp only [lift]
  split
  · rename_i h
    exact le_max_of_le_left h
  · rw [norm_zero]
    exact le_max_right _ _

variable {D : ℝ}

private theorem pull_term (hD : ∀ i ∈ b, ∀ x, ‖i.f x‖ ≤ D)
    (l : List (Label b)) (n : ℕ) (x : X) :
    term (l.map (lift D)) n (code b x) = term (l.map Subtype.val) n x := by
  unfold term
  rw [List.map_map, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  change (lift D i).f ((shift i)^[n] (code b x)) = _
  rw [← (equivariant i).iterate_right n x]
  exact ite_eq_left (hD _ i.property (i.val.T^[n] x))

private theorem pull_A (hD : ∀ i ∈ b, ∀ x, ‖i.f x‖ ≤ D)
    (l : List (Label b)) (n : ℕ) (x : X) :
    A (l.map (lift D)) n (code b x) = A (l.map Subtype.val) n x := by
  simp only [A, pull_term hD]

private theorem pull_Q (D : ℝ) (l : List (Label b)) (ms : List ℕ)
    (F : State b → ℝ) (x : X) :
    Q (dirs (l.map (lift D))) ms F (code b x) =
      Q (dirs (l.map Subtype.val)) ms (fun z => F (code b z)) x := by
  induction l generalizing ms x with
  | nil => rfl
  | cons i l ih =>
    cases ms with
    | nil => rfl
    | cons M ms =>
      simp only [dirs, List.map_cons, Q, avg]
      apply congrArg ((M : ℝ)⁻¹ * ·)
      refine Finset.sum_congr rfl fun m _ => ?_
      change Q (dirs (l.map (lift D))) ms F ((shift i)^[m + 1] (code b x)) = _
      rw [← (equivariant i).iterate_right (m + 1) x]
      exact ih _ _

/-- Use the standard Borel assertion on the pushforward and pull back its one
full-measure event. All finite averages agree pointwise on the coding map. -/
private theorem on_labels [IsProbabilityMeasure μ] {s r : ℕ} (h : StageSB.{u} s r)
    (hs : System μ b) (hD : ∀ i ∈ b, ∀ x, ‖i.f x‖ ≤ D)
    (j a : List (Label b)) (hj : j.length = s) (ha : a.length = r) :
    SpatialCauchy μ (dirs (j.map Subtype.val)) (A ((j ++ a).map Subtype.val)) := by
  have hc := h (μ.map (code b)) (j.map (lift D)) (a.map (lift D))
    (by simpa using hj) (by simpa using ha)
    (by rw [← List.map_append]; exact system hs D (j ++ a))
    (by rw [← List.map_append]; exact bounded D (j ++ a))
  rw [← List.map_append] at hc
  filter_upwards [ae_of_ae_map (measurable_code hs).aemeasurable hc] with x hx
  intro ε hε
  obtain ⟨R, hR⟩ := hx ε hε
  refine ⟨R, fun n hn m hm ms hms => ?_⟩
  have hm' : Sides (dirs (j.map (lift D))).length R ms := by
    simpa only [dirs, List.length_map] using hms
  simpa only [pull_Q, pull_A hD] using hR n hn m hm ms hm'

end Coding

/-- The standard Borel reduction for the spatial Cauchy assertion. The two
lists use a common alphabet, retaining the order and multiplicity of slots. -/
theorem stage_of_stageSB {s r : ℕ} (h : StageSB.{u} s r) : Stage.{u} s r := by
  intro X _ μ _ j a hj ha hs hb
  obtain ⟨D, hD⟩ := hb
  let J := j.attachWith (· ∈ j ++ a) fun _ hi => List.mem_append_left _ hi
  let K := a.attachWith (· ∈ j ++ a) fun _ hi => List.mem_append_right _ hi
  have hJ : J.map Subtype.val = j := by simp [J]
  have hK : K.map Subtype.val = a := by simp [K]
  have hc := Coding.on_labels h hs hD J K (by simpa [J] using hj) (by simpa [K] using ha)
  rwa [List.map_append, hJ, hK] at hc

end Spatial
