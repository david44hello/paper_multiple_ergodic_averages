-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Assertions
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Spatial

universe u v
variable {X : Type u} [MeasurableSpace X] {Y : Type v} [MeasurableSpace Y]

/-- Conditional measures over the root, together with the matched spatial
directions. Only the null-set implication of disintegration is needed. -/
structure Fibres (μ : Measure X) (ν : Measure Y) (J : List (X → X)) (V : List (Y → Y))
    (κ : X → Measure Y) : Prop where
  prob : ∀ x, IsProbabilityMeasure (κ x)
  null : ∀ p : Y → Prop, (∀ᵐ y ∂ν, p y) → ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, p y
  equiv : List.Forall₂ (fun T U => MeasurePreserving T μ μ ∧ Measurable U ∧
    ∀ᵐ x ∂μ, Measure.map U (κ x) = κ (T x)) J V

/-- Disintegration over a measurable root and matching measure-preserving
directions. Only the transformations on the root need to be invertible. -/
structure RootData (μ : Measure X) (ν : Measure Y) (J : List (X → X))
    (V : List (Y → Y)) (κ : Kernel X Y) where
  π : Y → X
  hπ : Measurable π
  joint : μ ⊗ₘ κ = ν.map (fun y => (π y, y))
  directions : List.Forall₂ (fun T U =>
    MeasurePreserving T μ μ ∧ MeasurePreserving U ν ν ∧
    (∃ e : X ≃ᵐ X, (e : X → X) = T) ∧ π ∘ U = T ∘ π) J V

/-- Data used from the representation of a single dual function in
Paik and Shmalo, §10.1, (17)–(18), with one copy of the last direction.
Each slot of the lower order list corresponds to one of the other slots.
The identity concerns a single time, before taking any spatial averages. -/
def DualLift (μ : Measure X) (J : List (X → X)) (a : List (Slot X)) (r : ℕ) : Prop :=
  ∃ (Y : Type u) (_m : MeasurableSpace Y) (_y : StandardBorelSpace Y) (ν : Measure Y) (_p : IsProbabilityMeasure ν)
      (b c : List (Slot Y)) (κ : Kernel X Y) (_k : IsMarkovKernel κ) (K : Y → ℂ),
    b.length = J.length ∧ c.length = r ∧
    System ν (b ++ c) ∧ Bdd (b ++ c) ∧ Nonempty (RootData μ ν J (dirs b) κ) ∧
    Measurable K ∧ (∃ D : ℝ, ∀ y, ‖K y‖ ≤ D) ∧
    ∀ᵐ x ∂μ, ∀ n : ℕ, term a n x = ∫ y, K y * term (b ++ c) n y ∂κ x

end Spatial
