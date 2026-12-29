-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Unscaled logarithmic moment for a rectangle of dimension d. -/
def holderMoment (d : ℕ) (z : ℝ) : ℝ :=
  z * (1 + max (Real.log z) 0) ^ (d - 1)

/-- Fixed-threshold form of the product maximal inequality of N. A. Fava,
*Weak type inequalities for product operators*, Studia Math. 42 (1972),
Part I, §2. The constant may absorb the rescaling of the logarithm at t.
The exceptional set is expressed using finite rectangular averages. -/
def HolderFava (μ : Measure X) : Prop :=
  ∀ J : List (X → X), J ≠ [] → (∀ T ∈ J, MeasurePreserving T μ μ) →
    ∀ t : ℝ, 0 < t → ∃ K : ℝ, 0 < K ∧
      ∀ g : X → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      Integrable (fun x => holderMoment J.length (g x)) μ →
      μ {x | ∃ ms : List ℕ, ms.length = J.length ∧ t < Q J ms g x} ≤
        ENNReal.ofReal (K * ∫ x, holderMoment J.length (g x) ∂μ)

end Spatial
