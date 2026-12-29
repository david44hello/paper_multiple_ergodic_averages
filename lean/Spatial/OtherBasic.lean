-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.Shape
public import Spatial.Limit
public import Spatial.Birkhoff

/-!
# Other spatial averages for the band error (§4.3)

The rectangle hypothesis `Result` passes to any representative of the limit.
For `ShapeAverages` we use a single everywhere bounded representative, independent
of the width of the band. Its error functions are admissible inputs even when
the original representative of the limit was unbounded on a null set.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace Spatial

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {J G : List (X → X)} {a : List (Slot X)} {L L' : X → ℂ}

/-- Each error only depends on the limit at its starting point. -/
theorem error_congr_ae (h : L =ᵐ[μ] L') (a : List (Slot X)) (C : ℝ) (N : ℕ) :
    bandDeviation a L C N =ᵐ[μ] bandDeviation a L' C N := by
  filter_upwards [h] with x hx
  simp only [bandDeviation, hx]

/-- All the finite rectangles at a fixed band width agree on a single conull set. -/
theorem Result.congr_limit (hr : Result μ J a L)
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (h : L =ᵐ[μ] L') :
    Result μ J a L' := by
  intro C hC
  have hq : ∀ᵐ x ∂μ, ∀ N ms, Q J ms (bandDeviation a L C N) x = Q J ms (bandDeviation a L' C N) x := by
    refine ae_all_iff.mpr fun N => ae_all_iff.mpr fun ms => ?_
    have ht := Means.tendsto_Q hJ (f := fun _ => bandDeviation a L C N) (g := bandDeviation a L' C N)
      (by
        filter_upwards [error_congr_ae h a C N] with x hx
        rw [hx]
        exact tendsto_const_nhds) ms
    filter_upwards [ht] with x hx
    exact tendsto_nhds_unique tendsto_const_nhds hx
  filter_upwards [hr C hC, hq] with x hx heq
  simpa only [heq] using hx

/-- A bounded version of a norm limit for bounded inputs. -/
theorem NormLimit.bounded_version (hl : NormLimit μ 2 a L) (hb : Bdd a) :
    ∃ L' : X → ℂ, NormLimit μ 2 a L' ∧ L' =ᵐ[μ] L ∧ ∃ D : ℝ, ∀ x, ‖L' x‖ ≤ D := by
  obtain ⟨D, hD⟩ := hb
  have hpos : 0 ≤ max 0 D := le_max_left _ _
  have ha := Means.bound_A hpos (a := a) (fun i hi x => (hD i hi x).trans (le_max_right ..))
  obtain ⟨L', hl', hb', heq⟩ := bounded_limit (pow_nonneg hpos _) ha hl
  exact ⟨L', hl', heq, _, hb'⟩

/-- Choose one bounded representative for every band and every operator family. -/
theorem Result.bounded_rep (hr : Result μ J a L)
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hb : Bdd a) (hl : NormLimit μ 2 a L) :
    ∃ L' : X → ℂ, NormLimit μ 2 a L' ∧ L' =ᵐ[μ] L ∧ (∃ D : ℝ, ∀ x, ‖L' x‖ ≤ D) ∧
      Result μ J a L' := by
  obtain ⟨L', hl', heq, hb'⟩ := hl.bounded_version hb
  exact ⟨L', hl', heq, hb', hr.congr_limit hJ heq.symm⟩

/-- Measurability, positivity and a bound independent of the inner length. -/
theorem shape_error_bounds (hs : System μ a) (hb : Bdd a) (hl : Measurable L)
    (hlb : ∃ D : ℝ, ∀ x, ‖L x‖ ≤ D) (C : ℝ) :
    (∀ N, Measurable (bandDeviation a L C N)) ∧ (∀ N x, 0 ≤ bandDeviation a L C N x) ∧
      ∃ D : ℝ, ∀ N x, bandDeviation a L C N x ≤ D := by
  obtain ⟨D, hd⟩ := hb
  obtain ⟨E, he⟩ := hlb
  have ha := Means.bound_A (le_max_left 0 D) (a := a)
    (fun i hi x => (hd i hi x).trans (le_max_right ..))
  have hmem (N : ℕ) : N ∈ band C N := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩
  refine ⟨fun N => ?_, fun N x => ?_, (max 0 D) ^ a.length + E, fun N x => ?_⟩
  · have hm := Finset.measurable_sup' (s := band C N) ⟨N, hmem N⟩
      (f := fun n x => ‖A a n x - L x‖) (fun n _ => ((Means.meas_A hs n).sub hl).norm)
    convert hm using 1
    funext x
    exact (Finset.sup'_apply (s := band C N) (C := fun _ : X => ℝ)
      ⟨N, hmem N⟩ (fun n y => ‖A a n y - L y‖) x).symm
  · exact (norm_nonneg (A a N x - L x)).trans
      (Finset.le_sup' (fun n => ‖A a n x - L x‖) (hmem N))
  · exact Finset.sup'_le ⟨N, hmem N⟩ _
      (fun n _ => (norm_sub_le _ _).trans (add_le_add (ha n x) (he x)))

variable [IsFiniteMeasure μ] {ι : Type*} [Preorder ι]

/-- Joint convergence on any countable directed family, for an everywhere
bounded version of the norm limit. -/
theorem Result.other_atTop [Countable ι] [Nonempty ι] [IsDirectedOrder ι]
    (hr : Result μ J a L) (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    (hs : System μ a) (hb : Bdd a) (hl : NormLimit μ 2 a L)
    {P : ι → (X → ℝ) → X → ℝ} (hP : ShapeAverages μ J P) :
    ∃ L' : X → ℂ, NormLimit μ 2 a L' ∧ L' =ᵐ[μ] L ∧ (∃ D : ℝ, ∀ x, ‖L' x‖ ≤ D) ∧
      ∀ C : ℝ, 1 ≤ C → ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∃ B : ι,
        ∀ N ≥ R, ∀ b ≥ B, |P b (bandDeviation a L' C N) x| < ε := by
  obtain ⟨L', hl', heq, hbd, hr'⟩ := hr.bounded_rep hJ hb hl
  refine ⟨L', hl', heq, hbd, fun C hC => ?_⟩
  obtain ⟨hm, hn, hu⟩ := shape_error_bounds hs hb hl'.1 hbd C
  exact shape_of_joint_atTop hP (fun T hT => (hJ T hT).measurable) hm hn hu (hr' C hC)

/-- The single-parameter assertion of §4.3, with the same threshold for both lengths. -/
theorem Result.other (hr : Result μ J a L) (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    (hs : System μ a) (hb : Bdd a) (hl : NormLimit μ 2 a L)
    {P : ℕ → (X → ℝ) → X → ℝ} (hP : ShapeAverages μ J P) :
    ∃ L' : X → ℂ, NormLimit μ 2 a L' ∧ L' =ᵐ[μ] L ∧ (∃ D : ℝ, ∀ x, ‖L' x‖ ≤ D) ∧
      ∀ C : ℝ, 1 ≤ C → ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ,
        ∀ N ≥ R, ∀ b ≥ R, |P b (bandDeviation a L' C N) x| < ε := by
  obtain ⟨L', hl', heq, hbd, hr'⟩ := hr.bounded_rep hJ hb hl
  refine ⟨L', hl', heq, hbd, fun C hC => ?_⟩
  obtain ⟨hm, hn, hu⟩ := shape_error_bounds hs hb hl'.1 hbd C
  exact shape_of_joint hP hJ hm hn hu (hr' C hC)

/-- Several independent sides, with no restriction on their ratios. -/
theorem Result.other_sides {κ : Type*} [Fintype κ]
    (hr : Result μ J a L) (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    (hs : System μ a) (hb : Bdd a) (hl : NormLimit μ 2 a L)
    {P : (κ → ℕ) → (X → ℝ) → X → ℝ} (hP : ShapeAverages μ J P) :
    ∃ L' : X → ℂ, NormLimit μ 2 a L' ∧ L' =ᵐ[μ] L ∧ (∃ D : ℝ, ∀ x, ‖L' x‖ ≤ D) ∧
      ∀ C : ℝ, 1 ≤ C → ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ,
        ∀ N ≥ R, ∀ b : κ → ℕ, (∀ i, R ≤ b i) → |P b (bandDeviation a L' C N) x| < ε := by
  obtain ⟨L', hl', heq, hbd, hr'⟩ := hr.bounded_rep hJ hb hl
  refine ⟨L', hl', heq, hbd, fun C hC => ?_⟩
  obtain ⟨hm, hn, hu⟩ := shape_error_bounds hs hb hl'.1 hbd C
  exact shape_of_joint_sides hP (fun T hT => (hJ T hT).measurable) hm hn hu (hr' C hC)

/-- Rectangular averages along commuting generators containing powers of the
specified directions in their group. The fixed-input convergence follows from
the scalar Birkhoff theorem and the rectangular tail argument. -/
theorem ShapeAverages.rectangles (hG : ∀ S ∈ G, MeasurePreserving S μ μ)
    (hc : ∀ S ∈ G, ∀ T ∈ G, Function.Commute S T) {ms : ι → List ℕ}
    (hpos : ∀ b, Sides G.length 1 (ms b))
    (hm : ∀ R, ∀ᶠ b in atTop, Sides G.length R (ms b))
    (hp : ∀ T ∈ J, ∃ q : ℕ, 0 < q ∧ ∃ u : Equiv.Perm X, T^[q] = (u : X → X) ∧
      u ∈ Subgroup.closure {v : Equiv.Perm X | (v : X → X) ∈ G}) :
    ShapeAverages μ J (fun b => Q G (ms b)) := by
  refine ShapeAverages.of_rectangles hG hc hpos hm hp ?_
  rintro g ⟨hg, D, hD⟩
  obtain ⟨l, _, _, _, ht⟩ := ae_Q_limit (scalarBirkhoff μ) hG hg hD
  filter_upwards [ht] with x hx
  refine ⟨l x, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := hx ε hε
  filter_upwards [hm R] with b hb
  rw [Real.dist_eq]
  exact hR _ hb

/-- Change all spatial directions and their number. Every new side length is
independent. The conclusion holds for the original representative since these
new operators, too, are finite sums of measure-preserving translates. -/
theorem Result.replace_rectangles (hr : Result μ J a L)
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    (hs : System μ a) (hb : Bdd a) (hl : NormLimit μ 2 a L)
    (hG : ∀ S ∈ G, MeasurePreserving S μ μ)
    (hc : ∀ S ∈ G, ∀ T ∈ G, Function.Commute S T)
    (hp : ∀ T ∈ J, ∃ q : ℕ, 0 < q ∧ ∃ u : Equiv.Perm X, T^[q] = (u : X → X) ∧
      u ∈ Subgroup.closure {v : Equiv.Perm X | (v : X → X) ∈ G}) :
    Result μ G a L := by
  -- Force positivity even at the small indices where some entries are zero.
  let ms (b : Fin G.length → ℕ) := List.ofFn fun i => max 1 (b i)
  have hpos : ∀ b, Sides G.length 1 (ms b) := by
    intro b
    refine ⟨List.length_ofFn, fun m hm => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    exact le_max_left _ _
  have hm : ∀ R, ∀ᶠ b in atTop, Sides G.length R (ms b) := by
    intro R
    filter_upwards [eventually_ge_atTop (fun _ : Fin G.length => R)] with b h
    refine ⟨List.length_ofFn, fun m hm' => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm'
    exact (h i).trans (le_max_right _ _)
  obtain ⟨L', _, heq, _, ht⟩ :=
    hr.other_sides hJ hs hb hl (ShapeAverages.rectangles hG hc hpos hm hp)
  refine Result.congr_limit (L := L') ?_ hG heq
  intro C hC
  filter_upwards [ht C hC] with x hx
  intro ε hε
  obtain ⟨R, hR⟩ := hx ε hε
  refine ⟨max 1 R, fun N hN ns hns => ?_⟩
  let b (i : Fin G.length) := ns.get (Fin.cast hns.1.symm i)
  have hb' (i) : max 1 R ≤ b i := hns.2 _ (List.get_mem _ _)
  have heq' : ms b = ns := by
    have he : (fun i => max 1 (b i)) = b :=
      funext fun i => max_eq_right ((le_max_left _ _).trans (hb' i))
    exact (congrArg List.ofFn he).trans
      ((List.ofFn_congr hns.1 ns.get).symm.trans (List.ofFn_get ns))
  have h := hR N ((le_max_right _ _).trans hN) b (fun i => (le_max_right _ _).trans (hb' i))
  simpa only [heq'] using h

end Spatial
