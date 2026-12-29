-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.StrongLaw
public import Mathlib.Tactic

@[expose] public section
noncomputable section
universe u v
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial
variable {X : Type*}

/-- A single spatial average on the positive interval from 1 through M. -/
def avg (T : X → X) (M : ℕ) (g : X → ℝ) (x : X) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, g (T^[m+1] x)

/-- The first direction acts on the mean in the remaining directions. -/
def Q : List (X → X) → List ℕ → (X → ℝ) → X → ℝ
  | [], _, g => g
  | _ :: _, [], g => g
  | T :: Ts, M :: Ms, g => avg T M (Q Ts Ms g)

/-- Exactly s independent lengths, each at least R. -/
def Sides (s R : ℕ) (ms : List ℕ) : Prop :=
  ms.length = s ∧ ∀ m ∈ ms, R ≤ m

/-- Independent convergence in an inner length and s spatial lengths. -/
def Joint (s : ℕ) (u : ℕ → List ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ N ≥ R, ∀ ms, Sides s R ms → |u N ms| < ε

variable [MeasurableSpace X]

/-- Each occurrence of an automorphism carries its own input. -/
structure Slot (X : Type*) [MeasurableSpace X] where
  T : X ≃ᵐ X
  f : X → ℂ

def dirs (a : List (Slot X)) : List (X → X) := a.map (fun i => (i.T : X → X))

def System (μ : Measure X) (a : List (Slot X)) : Prop :=
  (∀ i ∈ a, MeasurePreserving i.T μ μ ∧ Measurable i.f) ∧
  ∀ i ∈ a, ∀ j ∈ a, Function.Commute i.T j.T

def Bdd (a : List (Slot X)) : Prop := ∃ D : ℝ, ∀ i ∈ a, ∀ x, ‖i.f x‖ ≤ D

def term (a : List (Slot X)) (n : ℕ) (x : X) : ℂ :=
  (a.map (fun i => i.f (i.T^[n] x))).prod

def A (a : List (Slot X)) (N : ℕ) (x : X) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, term a (n+1) x

def band (C : ℝ) (N : ℕ) : Finset ℕ := Finset.Icc N (max N ⌊C * N⌋₊)

def bandMax (C : ℝ) (N : ℕ) (g : ℕ → ℝ) : ℝ :=
  (band C N).sup' ⟨N, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩ g

def bandDeviation (a : List (Slot X)) (L : X → ℂ) (C : ℝ) (N : ℕ) (x : X) : ℝ :=
  bandMax C N fun n => ‖A a n x - L x‖

def NormLimit (μ : Measure X) (p : ℝ≥0∞) (a : List (Slot X)) (L : X → ℂ) : Prop :=
  Measurable L ∧ MemLp L p μ ∧
  Tendsto (fun n => eLpNorm (fun x => A a n x - L x) p μ) atTop (𝓝 0)

def Result (μ : Measure X) (J : List (X → X)) (a : List (Slot X)) (L : X → ℂ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ᵐ x ∂μ, Joint J.length fun N ms => Q J ms (bandDeviation a L C N) x

end Spatial

namespace Spatial
variable {X : Type*} [MeasurableSpace X]

def RealUnit (f : X → ℂ) : Prop := (∀ x, ‖f x‖ ≤ 1) ∧ (∀ x, (f x).im = 0)

/-- Relative direction for the input at `l` when removing the input at `j`. -/
def gramU (j l : Slot X) : X → X := j.T ∘ l.T.symm

/-- The universal, unaveraged assertion at r. -/
def Pointwise (r : ℕ) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a : List (Slot X)), a.length = r → System μ a → Bdd a →
      ∀ᵐ x ∂μ, ∃ l : ℂ, Tendsto (fun n => A a n x) atTop (𝓝 l)

/-- Relabel the k inputs by listing the s spatial slots first, then the r others. -/
def Rect (s r : ℕ) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (j a : List (Slot X)), j.length = s → a.length = r →
    System μ (j ++ a) → Bdd (j ++ a) →
      ∃ L, NormLimit μ 2 (j ++ a) L ∧ Result μ (dirs j) (j ++ a) L

/-- The bounded-input instance of the commuting pair theorem
(Guo, Xiao and Zhang, Theorem 1.1), with positive time indices. -/
def PairInput : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T U : X → X), MeasurePreserving T μ μ → MeasurePreserving U μ μ →
    Function.Commute T U → ∀ f g : X → ℂ, Measurable f → Measurable g →
    MemLp f ∞ μ → MemLp g ∞ μ →
    ∀ᵐ x ∂μ, ∃ l : ℂ, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, f (T^[n+1] x) * g (U^[n+1] x)) atTop (𝓝 l)
end Spatial

namespace Spatial
open ProbabilityTheory
open scoped Classical

abbrev Vertex (n : ℕ) := Fin n → Bool
abbrev Corners (n : ℕ) (X : Type u) := Vertex n → X
abbrev Nonroot (n : ℕ) := {e : Vertex n // ∃ l, e l = true}

variable {n : ℕ} {X : Type u} [MeasurableSpace X]

def root (z : Corners n X) : X := z (fun _ => false)
def diagMap (S : X → X) (z : Corners n X) : Corners n X := fun e => S (z e)
def faceMap (R : X → X) (l : Fin n) (z : Corners n X) : Corners n X :=
  fun e => if e l then z e else R (z e)

def vertexProd (h : Nonroot n → X → ℂ) (z : Corners n X) : ℂ :=
  ∏ e : Nonroot n, h e (z e.val)

/-- Marginal, diagonal and side symmetries of the ratio cube. -/
structure RatioCube (μ : Measure X) (i : Slot X) (b : List (Slot X))
    (ν : Measure (Corners b.length X)) (κ : Kernel X (Corners b.length X)) : Prop where
  joint : μ ⊗ₘ κ = ν.map (fun z => (root z, z))
  diag : MeasurePreserving (diagMap i.T) ν ν
  side : ∀ l : Fin b.length, MeasurePreserving
    (faceMap ((b.get l).T ∘ i.T.symm) l) ν ν

/-- A single dual function on the root, in the representation of
Paik and Shmalo §10.1, equation (17), with one final direction. -/
def RootDual (μ : Measure X) (S : X → X) (ν : Measure (Corners n X))
    (κ : Kernel X (Corners n X)) (f : X → ℂ) : Prop :=
  ∃ (K : Corners n X → ℂ) (h : Nonroot n → X → ℂ),
    Measurable K ∧ (∃ D : ℝ, ∀ z, ‖K z‖ ≤ D) ∧
    (∀ᵐ z ∂ν, K (diagMap S z) = K z) ∧
    (∀ e, Measurable (h e)) ∧ (∃ D : ℝ, ∀ e x, ‖h e x‖ ≤ D) ∧
    ∀ᵐ x ∂μ, f x = ∫ z, K z * vertexProd h z ∂κ x
end Spatial

namespace Spatial
open ProbabilityTheory

open scoped ComplexConjugate
variable {X : Type u} [mX : MeasurableSpace X]

/-- Ratio directions of the remaining slots, then the chosen transformation. -/
def boxDirs (i : Slot X) (a : List (Slot X)) : List (X → X) :=
  a.map (fun l => gramU l i) ++ [(i.T : X → X)]

def boxDiff (R : X → X) (f : X → ℂ) (n : ℕ) (x : X) : ℂ :=
  f (R^[n] x) * conj (f x)

/-- The part of Host's seminorm theory used here, specialized to the
directions occurring in a commuting system. The functional B is left
arbitrary. The bound is Proposition 1, after permutation (Corollary 3).
The recurrence is the defining cube identity in Paik and Shmalo (16).
The shifted functional is invariant under a commuting translation. -/
structure BoxEstimates (μ : Measure X) (B : List (X → X) → (X → ℂ) → ℝ) : Prop where
  nonneg : ∀ R f, 0 ≤ B R f
  norm : ∀ (i : Slot X) (a : List (Slot X)), System μ (i :: a) →
    (∀ l ∈ i :: a, RealUnit l.f) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      eLpNorm (A (i :: a) N) 2 μ ≤ ENNReal.ofReal (B (boxDirs i a) i.f + ε)
  shift : ∀ (i j : Slot X) (a : List (Slot X)), System μ (j :: i :: a) →
    ∀ g : X → ℂ, Measurable g → RealUnit g → ∀ m : ℕ,
      B (boxDirs i a) (fun x => g ((gramU j i)^[m] x)) = B (boxDirs i a) g
  recurrence : ∀ (i j : Slot X) (a : List (Slot X)), System μ (j :: i :: a) → RealUnit i.f →
    Tendsto (fun H : ℕ => (H : ℝ)⁻¹ * ∑ n ∈ Finset.range H,
      B (boxDirs i a) (boxDiff (gramU j i) i.f (n+1)) ^ (2 ^ (a.length + 1) : ℕ))
      atTop (𝓝 (B (boxDirs i (j :: a)) i.f ^ (2 ^ (a.length + 2) : ℕ)))

/-- Host's box factor criterion (Lemma 4), for bounded real observables.
We use only the implication from a vanishing conditional expectation. -/
def HostFactor (μ : Measure X) (B : List (X → X) → (X → ℂ) → ℝ)
    (R : List (X → X)) (Z : MeasurableSpace X) : Prop :=
  letI : MeasurableSpace X := mX
  Z ≤ mX ∧ ∀ f : X → ℂ, Measurable f → RealUnit f →
    μ[fun x => (f x).re | Z] =ᵐ[μ] (fun _ => 0) → B R f = 0

/-- Density of the span of the root dual functions on a ratio cube
(Paik and Shmalo §10.1, p. 28, through (17)). Only the one-face
representation is used here. There are no lifted transformations in
this input. -/
def DualDensity (μ : Measure X) (i : Slot X) (b : List (Slot X))
    (Z : MeasurableSpace X) : Prop :=
  letI : MeasurableSpace X := mX
  ∃ (ν : Measure (Corners b.length X)) (_p : IsProbabilityMeasure ν)
      (κ : Kernel X (Corners b.length X)) (_k : IsMarkovKernel κ),
    RatioCube μ i b ν κ ∧
    ∀ f : X → ℂ, Measurable[Z] f → RealUnit f →
    ∀ ε : ℝ, 0 < ε → ∃ g : X → ℂ, Measurable g ∧ (∃ D : ℝ, ∀ x, ‖g x‖ ≤ D) ∧
      eLpNorm (fun x => f x - g x) 2 μ < ENNReal.ofReal ε ∧
      g ∈ Submodule.span ℂ {h : X → ℂ | RootDual μ i.T ν κ h}

/-- Existence of a box functional and factors satisfying the cited facts.
This does not prescribe a particular construction of either object. -/
def CubeAt (μ : Measure X) : Prop :=
  ∃ B, BoxEstimates μ B ∧
    ∀ (i : Slot X) (b : List (Slot X)), 2 ≤ b.length →
    System μ (i :: b) → (∀ l ∈ i :: b, RealUnit l.f) →
    ∃ Z : MeasurableSpace X, letI : MeasurableSpace X := mX
      HostFactor μ B (boxDirs i b) Z ∧ DualDensity μ i b Z

/-- Availability on standard Borel systems of Host's box estimates and
factor, with the dual representation of Paik and Shmalo. -/
def CubeInputs : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ], CubeAt μ
end Spatial

namespace Spatial
namespace FiniteSlots

variable {k : ℕ} {α : Type*} {X : Type u} [MeasurableSpace X]

/-- Read a family on the selected indices, in increasing order. -/
def slots (J : Finset (Fin k)) (a : Fin k → α) : List α :=
  (J.sort (· ≤ ·)).map a

variable (J : Finset (Fin k)) (a : Fin k → Slot X)

/-- Each length is attached to its own transformation. -/
def mean (M : Fin k → ℕ) : (X → ℝ) → X → ℝ :=
  Q (dirs (slots J a)) (slots J M)

/-- The rectangular assertion with the original indices. The null set may
depend on C. No lower bound on M is imposed off J. -/
def Conclusion (μ : Measure X) (J : Finset (Fin k)) (a : Fin k → Slot X) (L : X → ℂ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ,
    ∀ N ≥ R, ∀ M : Fin k → ℕ, (∀ i ∈ J, R ≤ M i) →
      |mean J a M (bandDeviation (List.ofFn a) L C N) x| < ε

/-- The limit exists and every measurable representative satisfies the assertion. -/
def Convergence (μ : Measure X) (q : ℝ≥0∞) (J : Finset (Fin k)) (a : Fin k → Slot X) : Prop :=
  (∃ L, NormLimit μ q (List.ofFn a) L) ∧
  ∀ L, NormLimit μ q (List.ofFn a) L → Conclusion μ J a L

/-- The number of independent lengths seen by slot i after merging.
It depends on membership in J, even when transformations coincide. -/
def dim (i : Fin k) : ℕ := if i ∈ J then J.card else J.card + 1

/-- Theorem 3 uses log⁺ ‖f‖ in the finite case and a pointwise bound at
infinity. -/
def LogInput (μ : Measure X) (d : ℕ) (p : ℝ≥0∞) (f : X → ℂ) : Prop :=
  1 ≤ p ∧ if p = ∞ then ∃ D : ℝ, ∀ x, ‖f x‖ ≤ D
  else Integrable (fun x =>
    ‖f x‖ ^ p.toReal * (1 + max (Real.log ‖f x‖) 0) ^ (d - 1)) μ

end FiniteSlots
end Spatial

namespace Spatial
variable {X : Type*} [MeasurableSpace X] {ι : Type*}

/-- The operator assumptions of §4.3 on real L∞ classes. The threshold in
`invariant` is uniform on the entire unit ball. We use the measure-preservation
proof for each direction to form its pullback on equivalence classes. -/
structure ShapeOperators [Preorder ι] (μ : Measure X) (J : List (X → X))
    (P : ι → Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ) : Prop where
  contract : ∀ b, ‖P b‖ ≤ 1
  positive : ∀ b g, 0 ≤ g → 0 ≤ P b g
  integral : ∀ b g, (∫ x, P b g x ∂μ) = ∫ x, g x ∂μ
  fixed : ∀ g, ∀ᵐ x ∂μ, ∃ l : ℝ, Tendsto (fun b => P b g x) atTop (𝓝 l)
  invariant : ∀ T ∈ J, ∀ hT : MeasurePreserving T μ μ, ∃ q : ℕ, 0 < q ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, ∀ g : Lp ℝ ∞ μ, ‖g‖ ≤ 1 →
      ‖P b (Lp.compMeasurePreserving T^[q] (hT.iterate q) g - g)‖ ≤ ε
end Spatial
