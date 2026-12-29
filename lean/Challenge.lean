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

namespace Spatial

open FiniteSlots

/-- Theorem 1. Given the box inputs of Host and Paik–Shmalo, for 2 ≤ r ≤ k
and any fixed k−r spatial slots, P(r) is equivalent to the rectangular
band conclusion for bounded measurable inputs on every commuting system
of probability-preserving automorphisms. -/
theorem thm_1_equivalence (cube : CubeInputs.{u})
    {k r : ℕ} (hr : 2 ≤ r) (hk : r ≤ k) (J : Finset (Fin k)) (hj : J.card = k-r) :
    Pointwise.{u} r ↔
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (a : Fin k → Slot X), System μ (List.ofFn a) → Bdd (List.ofFn a) →
        Convergence μ 2 J a := by sorry

/-- Theorem 1 with k ≥ 2. Given the same box inputs and the commuting pair
theorem, bounded measurable inputs on commuting probability-preserving
automorphisms satisfy the band conclusion with any k−2 spatial slots. -/
theorem thm_1_pair (cube : CubeInputs.{u}) (pair : PairInput.{u})
    {k : ℕ} (hk : 2 ≤ k) (J : Finset (Fin k)) (hj : J.card = k-2)
    {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a : Fin k → Slot X) (hs : System μ (List.ofFn a)) (hb : Bdd (List.ofFn a)) :
    Convergence μ 2 J a := by sorry

/-- Lemma 2. On a finite measure space a uniformly bounded nonnegative
measurable family converging to zero
almost everywhere retains this property after an independent spatial mean
along a measure-preserving transformation. -/
theorem lem_2_tail {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {s : ℕ} {D : ℝ}
    {b : List ℕ → X → ℝ} (hm : ∀ ms, Sides s 1 ms → Measurable (b ms))
    (hb : ∀ ms, Sides s 1 ms → ∀ x, 0 ≤ b ms x ∧ b ms x ≤ D)
    (hc : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ ms, Sides s R ms → |b ms x| < ε) :
    ∀ᵐ x ∂μ, Joint s (fun M ms => avg T M (b ms) x) := by sorry

/-- Lemma 2. The limit of independent rectangular means of a fixed
bounded measurable real function preserves its integral and bound for
measure-preserving maps of a finite measure space. -/
theorem lem_2_fixed {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {J : List (X → X)} (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    {D : ℝ} {b : X → ℝ} (hm : Measurable b) (hb : ∀ x, |b x| ≤ D) :
    ∃ L : X → ℝ, Measurable L ∧ (∀ x, |L x| ≤ D) ∧
      (∫ x, L x ∂μ) = (∫ x, b x ∂μ) ∧
      ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ ms, Sides J.length R ms →
        |Q J ms b x - L x| < ε := by sorry

/-- Section 4.3. Given the box inputs and P(r) for r ≥ 2, take bounded inputs
on a commuting probability system with r nonspatial slots and an L² limit.
Positive linear contractions on L∞ preserving integrals, converging almost
surely on each fixed input and asymptotically invariant in operator norm for
one positive power per spatial slot also average the error to zero for
each fixed C ≥ 1. The countable directed index includes several lengths. -/
theorem other_averages (cube : CubeInputs.{u}) {r : ℕ} (hr : 2 ≤ r) (hp : Pointwise.{u} r)
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (j a : List (Slot X)) (ha : a.length = r) (hs : System μ (j ++ a))
    (hb : Bdd (j ++ a)) {L : X → ℂ} (hl : NormLimit μ 2 (j ++ a) L)
    {ι : Type v} [Preorder ι] [Nonempty ι] [Countable ι] [IsDirectedOrder ι]
    {P : ι → Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ} (hP : ShapeOperators μ (dirs j) P)
    (C : ℝ) (hC : 1 ≤ C) :
    ∃ E : ℕ → Lp ℝ ∞ μ, (∀ N, ⇑(E N) =ᵐ[μ] bandDeviation (j ++ a) L C N) ∧
      ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∃ B : ι,
        ∀ N ≥ R, ∀ b ≥ B, |P b (E N) x| < ε := by sorry

/-- Section 4.3. Given the box inputs and P(r) for r ≥ 2, bounded inputs on
a commuting probability system with r nonspatial slots and an L² limit
allow rectangular means along commuting measure-preserving generators
whose group contains a positive power of each specified direction. -/
theorem other_rectangles (cube : CubeInputs.{u}) {r : ℕ} (hr : 2 ≤ r) (hp : Pointwise.{u} r)
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (j a : List (Slot X)) (ha : a.length = r) (hs : System μ (j ++ a))
    (hb : Bdd (j ++ a)) {L : X → ℂ} (hl : NormLimit μ 2 (j ++ a) L)
    {G : List (X → X)} (hG : ∀ S ∈ G, MeasurePreserving S μ μ)
    (hc : ∀ S ∈ G, ∀ T ∈ G, Function.Commute S T)
    (hpow : ∀ T ∈ dirs j, ∃ q : ℕ, 0 < q ∧ ∃ w : Equiv.Perm X, T^[q] = (w : X → X) ∧
      w ∈ Subgroup.closure {v : Equiv.Perm X | (v : X → X) ∈ G}) :
    Result μ G (j ++ a) L := by sorry

/-- Theorem 3. Given the box inputs and P(r) for 2 ≤ r ≤ k, take k commuting
probability-preserving automorphisms and k−r spatial slots. At exponents
at least one with reciprocal sum at most one, the stated logarithmic
moments for finite exponents and boundedness at infinity suffice. -/
theorem thm_3_log (cube : CubeInputs.{u})
    {k r : ℕ} (hr : 2 ≤ r) (hk : r ≤ k) (hp : Pointwise.{u} r)
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (J : Finset (Fin k)) (hj : J.card = k-r) (a : Fin k → Slot X)
    (hs : System μ (List.ofFn a)) (p : Fin k → ℝ≥0∞)
    (hsum : ∑ i, (p i).toReal⁻¹ ≤ 1)
    (hi : ∀ i, LogInput μ (dim J i) (p i) (a i).f) :
    Convergence μ 1 J a := by sorry

/-- Theorem 3. Given the box inputs and P(r) for 2 ≤ r ≤ k, take k commuting
probability-preserving automorphisms and k−r spatial slots. If all exponents
are at least one with reciprocal sum strictly less than one, ordinary Lᵖ
membership suffices, including essential boundedness at infinity. -/
theorem thm_3_strict (cube : CubeInputs.{u})
    {k r : ℕ} (hr : 2 ≤ r) (hk : r ≤ k) (hp : Pointwise.{u} r)
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (J : Finset (Fin k)) (hj : J.card = k-r) (a : Fin k → Slot X)
    (hs : System μ (List.ofFn a)) (p : Fin k → ℝ≥0∞)
    (hsum : ∑ i, (p i).toReal⁻¹ < 1)
    (hi : ∀ i, 1 ≤ p i ∧ MemLp (a i).f (p i) μ) :
    Convergence μ 1 J a := by sorry

/-- Theorem 3. For each d ≥ 2, r ≥ 2 and placement inside or outside J,
there is an example with one integrable input and all others equal to one.
Every smaller logarithmic power is
integrable, but even at C = 1 the spatial errors are unbounded almost surely. -/
theorem thm_3_sharp {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) (inside : Bool) :
    ∃ (X : Type) (_m : MeasurableSpace X) (μ : Measure X) (_p : IsProbabilityMeasure μ)
        (j a : List (Slot X)) (i : Slot X) (L : X → ℂ),
      j.length = (if inside then d else d-1) ∧ a.length = r ∧
      (i ∈ j ↔ inside = true) ∧ (i ∈ a ↔ inside = false) ∧
      (∃ b, (j ++ a).Perm (i :: b) ∧ ∀ l ∈ b, l.f = fun _ => 1) ∧
      System μ (j ++ a) ∧ Integrable i.f μ ∧
      (∀ α : ℝ, Integrable (fun x => ‖i.f x‖ * (1 + Real.posLog ‖i.f x‖) ^ α) μ ↔
        α < (d : ℝ) - 1) ∧
      (∀ x, L x = ∫ y, i.f y ∂μ) ∧ NormLimit μ 1 (j ++ a) L ∧
      ∀ L', NormLimit μ 1 (j ++ a) L' → ∀ᵐ x ∂μ,
        (∀ B : ℝ, ∀ D : ℕ, ∃ N ≥ D, ∃ ms, Sides (dirs j).length D ms ∧
          B < Q (dirs j) ms (bandDeviation (j ++ a) L' 1 N) x) ∧
        ¬ Joint (dirs j).length (fun N ms => Q (dirs j) ms (bandDeviation (j ++ a) L' 1 N) x) := by sorry

end Spatial
