-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Extension
public import Spatial.FiniteSlots
public import Spatial.Pair
public import Spatial.Sharpness
public import Spatial.Other
public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

open FiniteSlots
universe u v

/-- Theorem 1. Given the box inputs of Host and Paik–Shmalo, for 2 ≤ r ≤ k
and any fixed k−r spatial slots, P(r) is equivalent to the rectangular
band conclusion for bounded measurable inputs on every commuting system
of probability-preserving automorphisms. -/
theorem thm_1_equivalence (cube : CubeInputs.{u})
    {k r : ℕ} (hr : 2 ≤ r) (hk : r ≤ k) (J : Finset (Fin k)) (hj : J.card = k-r) :
    Pointwise.{u} r ↔
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (a : Fin k → Slot X), System μ (List.ofFn a) → Bdd (List.ofFn a) →
        Convergence μ 2 J a := by
  have hc : Jᶜ.card = r := by rw [Finset.card_compl, Fintype.card_fin, hj]; omega
  exact (equivalence cube hr (k-r)).trans (rect_iff J hj hc)

/-- Theorem 1 with k ≥ 2. Given the same box inputs and the commuting pair
theorem, bounded measurable inputs on commuting probability-preserving
automorphisms satisfy the band conclusion with any k−2 spatial slots. -/
theorem thm_1_pair (cube : CubeInputs.{u}) (pair : PairInput.{u})
    {k : ℕ} (hk : 2 ≤ k) (J : Finset (Fin k)) (hj : J.card = k-2)
    {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a : Fin k → Slot X) (hs : System μ (List.ofFn a)) (hb : Bdd (List.ofFn a)) :
    Convergence μ 2 J a := by
  exact (thm_1_equivalence cube le_rfl hk J hj).mp (pair_pointwise pair) μ a hs hb

/-- Lemma 2. On a finite measure space a uniformly bounded nonnegative
measurable family converging to zero
almost everywhere retains this property after an independent spatial mean
along a measure-preserving transformation. -/
theorem lem_2_tail {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {s : ℕ} {D : ℝ}
    {b : List ℕ → X → ℝ} (hm : ∀ ms, Sides s 1 ms → Measurable (b ms))
    (hb : ∀ ms, Sides s 1 ms → ∀ x, 0 ≤ b ms x ∧ b ms x ≤ D)
    (hc : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ ms, Sides s R ms → |b ms x| < ε) :
    ∀ᵐ x ∂μ, Joint s (fun M ms => avg T M (b ms) x) :=
  ae_avg_of_sides (scalarBirkhoff μ) hT hm hb hc

/-- Lemma 2. The limit of independent rectangular means of a fixed
bounded measurable real function preserves its integral and bound for
measure-preserving maps of a finite measure space. -/
theorem lem_2_fixed {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {J : List (X → X)} (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    {D : ℝ} {b : X → ℝ} (hm : Measurable b) (hb : ∀ x, |b x| ≤ D) :
    ∃ L : X → ℝ, Measurable L ∧ (∀ x, |L x| ≤ D) ∧
      (∫ x, L x ∂μ) = (∫ x, b x ∂μ) ∧
      ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ ms, Sides J.length R ms →
        |Q J ms b x - L x| < ε :=
  ae_Q_limit (scalarBirkhoff μ) hJ hm hb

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
        ∀ N ≥ R, ∀ b ≥ B, |P b (E N) x| < ε := by
  have hsub : j ⊆ j ++ a := fun _ hj => List.mem_append_left _ hj
  have hJ := Means.mp (Means.subsys hs hsub)
  have h := Stage.bounded (all_stages cube hr hp j.length) j a rfl ha hs hb L hl
  exact ⟨errorClass hs hb hl C, errorClass_ae_eq hs hb hl C,
    h.other_Linfty_atTop hJ hs hb hl hP C hC⟩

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
    Result μ G (j ++ a) L := by
  have hsub : j ⊆ j ++ a := fun _ hj => List.mem_append_left _ hj
  have hJ := Means.mp (Means.subsys hs hsub)
  have h := Stage.bounded (all_stages cube hr hp j.length) j a rfl ha hs hb L hl
  exact h.replace_rectangles hJ hs hb hl hG hc hpow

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
    Convergence μ 1 J a := by
  have hc : Jᶜ.card = r := by rw [Finset.card_compl, Fintype.card_fin, hj]; omega
  exact of_log (Stage.logarithmic (all_stages cube hr hp (k-r))) J a hj hc hs p hsum hi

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
    Convergence μ 1 J a := by
  have hc : Jᶜ.card = r := by rw [Finset.card_compl, Fintype.card_fin, hj]; omega
  exact of_strict (Stage.strict (all_stages cube hr hp (k-r))) J a hj hc hs p hsum hi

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
        ¬ Joint (dirs j).length (fun N ms => Q (dirs j) ms (bandDeviation (j ++ a) L' 1 N) x) := by
  let : NeZero d := ⟨by omega⟩
  refine ⟨SharpSpace d, inferInstance, sharpMeasure d, inferInstance, sharpJ d inside,
    sharpRest d inside r, sharpMain d, sharpLimit d, sharpJ_length d inside,
    sharpRest_length d inside r (by intro; omega), sharpMain_mem_J d inside,
    sharpMain_mem_rest d inside r, ⟨_, sharpSlots_perm d inside r, ?_⟩, sharp_system d inside r,
    sharpMain_integrable hd, sharpMain_moment_iff hd, sharpLimit_eq_integral,
    sharp_normLimit hd inside r, fun _ hl => sharp_all_limits hd inside r hl⟩
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    rfl
  · obtain rfl := (List.mem_replicate.mp h).2
    rfl

end Spatial
