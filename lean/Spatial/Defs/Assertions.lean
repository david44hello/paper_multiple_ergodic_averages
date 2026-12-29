-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

universe u

/-- Spatial Cauchy criterion for a sequence indexed by positive lengths. -/
def SpatialCauchy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J : List (X → X)) (u : ℕ → X → ℂ) : Prop :=
  ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ n ≥ R, ∀ m ≥ R,
    ∀ ms, Sides J.length R ms → Q J ms (fun y => ‖u n y - u m y‖) x < ε

/-- The induction assertion, before identifying the limit or passing to the band. -/
def Stage (s r : ℕ) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (j a : List (Slot X)), j.length = s → a.length = r →
    System μ (j ++ a) → Bdd (j ++ a) →
    SpatialCauchy μ (dirs j) (A (j ++ a))

end Spatial
