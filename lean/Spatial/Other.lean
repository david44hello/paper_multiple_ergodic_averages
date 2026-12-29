-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.OtherBasic

/-!
# Replacement by operators on real L∞ (§4.3)

`ShapeOperators` states the hypotheses on equivalence classes. Its action on
representatives satisfies `ShapeAverages`. For the band error the class is
defined for every representative of the norm limit, including representatives
which are unbounded on a null set.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

variable {X : Type*} [MeasurableSpace X] {ι : Type*}

variable {μ : Measure X} {J : List (X → X)}
    {P : ι → Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ} {g : X → ℝ}

/-- Every pointwise bounded measurable test function is admissible. -/
theorem ShapeBounded.memLp_top (hg : ShapeBounded g) (μ : Measure X) : MemLp g ∞ μ := by
  obtain ⟨hm, D, hd⟩ := hg
  exact memLp_top_of_bound hm.aestronglyMeasurable D
    (ae_of_all μ fun x => (Real.norm_eq_abs _).trans_le (hd x))

/-- Apply an operator to the L∞ class of a representative. The value zero
outside L∞ just makes this a total map on functions for `ShapeAverages`. -/
def shapeOperatorRep (P : ι → Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ) (b : ι) (g : X → ℝ) : X → ℝ := by
  classical
  exact if hg : MemLp g ∞ μ then ⇑(P b (hg.toLp g)) else 0

theorem shapeOperatorRep_eq (P : ι → Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ) (b : ι)
    (hg : MemLp g ∞ μ) : shapeOperatorRep P b g = ⇑(P b (hg.toLp g)) := by
  rw [shapeOperatorRep, dite_eq_left hg]

private theorem shape_norm_toLp_le (hg : MemLp g ∞ μ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x, |g x| ≤ D) : ‖hg.toLp g‖ ≤ D := by
  apply Lp.norm_le_of_ae_bound_top hD
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx, Real.norm_eq_abs]
  exact h x

private theorem shape_ae_norm (f : Lp ℝ ∞ μ) : ∀ᵐ x ∂μ, |f x| ≤ ‖f‖ := by
  filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp f)] with x hx
  rw [Real.norm_eq_abs] at hx
  exact hx

variable [Preorder ι]

/-- Transfer the class-level operator hypotheses to bounded representatives.
Linearity and positivity on classes give precisely the a.e. statements in
`ShapeAverages`. No simultaneous choice of representatives preserving all
pointwise identities is required. -/
theorem ShapeOperators.averages (hP : ShapeOperators μ J P)
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) :
    ShapeAverages μ J (shapeOperatorRep P) where
  measurable b g hg := by
    rw [shapeOperatorRep_eq P b (hg.memLp_top μ)]
    exact (Lp.stronglyMeasurable _).measurable
  contract b g hm D hd := by
    have hg := ShapeBounded.memLp_top (g := g) ⟨hm, D, hd⟩ μ
    rw [shapeOperatorRep_eq P b hg]
    filter_upwards [shape_ae_norm (P b (hg.toLp g))] with x hx
    calc
      _ ≤ ‖P b‖ * ‖hg.toLp g‖ := hx.trans ((P b).le_opNorm _)
      _ ≤ 1 * ‖hg.toLp g‖ := mul_le_mul_of_nonneg_right (hP.contract b) (norm_nonneg _)
      _ ≤ D := by rw [one_mul]; exact shape_norm_toLp_le hg ((abs_nonneg _).trans (hd x)) hd
  positive b g hg hn := by
    have hm := hg.memLp_top μ
    rw [shapeOperatorRep_eq P b hm]
    apply (Lp.coeFn_nonneg _).mpr
    apply hP.positive
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [hm.coeFn_toLp] with x hx
    exact (hn x).trans_eq hx.symm
  add b g h hg hh := by
    have mg := hg.memLp_top μ
    have mh := hh.memLp_top μ
    change shapeOperatorRep P b (g + h) =ᵐ[μ] shapeOperatorRep P b g + shapeOperatorRep P b h
    rw [shapeOperatorRep_eq P b (mg.add mh), mg.toLp_add mh, map_add,
      shapeOperatorRep_eq P b mg, shapeOperatorRep_eq P b mh]
    exact Lp.coeFn_add _ _
  smul b c g hg := by
    have mg := hg.memLp_top μ
    change shapeOperatorRep P b (c • g) =ᵐ[μ] c • shapeOperatorRep P b g
    rw [shapeOperatorRep_eq P b (mg.const_smul c), mg.toLp_const_smul c, map_smul,
      shapeOperatorRep_eq P b mg]
    exact Lp.coeFn_smul _ _
  congr b g h hg hh he := by
    have mg := hg.memLp_top μ
    have mh := hh.memLp_top μ
    rw [shapeOperatorRep_eq P b mg, shapeOperatorRep_eq P b mh, mg.toLp_congr mh he]
  integral b g hg := by
    have mg := hg.memLp_top μ
    rw [shapeOperatorRep_eq P b mg]
    exact (hP.integral b _).trans (integral_congr_ae mg.coeFn_toLp)
  fixed g hg := by
    simp only [shapeOperatorRep_eq P _ (hg.memLp_top μ)]
    exact hP.fixed _
  invariant T hT := by
    have ht := hJ T hT
    obtain ⟨q, hq, hi⟩ := hP.invariant T hT ht
    refine ⟨q, hq, fun ε hε => ?_⟩
    filter_upwards [hi ε hε] with b hb
    intro g hm h
    have mg := ShapeBounded.memLp_top (g := g) ⟨hm, 1, h⟩ μ
    have mt := mg.comp_measurePreserving (ht.iterate q)
    have bound := hb _ (shape_norm_toLp_le mg zero_le_one h)
    rw [Lp.toLp_compMeasurePreserving] at bound
    change ∀ᵐ x ∂μ, |shapeOperatorRep P b (g ∘ T^[q] - g) x| ≤ ε
    rw [shapeOperatorRep_eq P b (mt.sub mg), mt.toLp_sub mg]
    exact (shape_ae_norm _).mono fun _ hx => hx.trans bound

variable {a : List (Slot X)} {L L' : X → ℂ}

/-- The band error for an arbitrary representative of the norm limit is
essentially bounded. The everywhere bounded version supplies the estimate. -/
theorem error_memLp_top (hs : System μ a) (hb : Bdd a) (hl : NormLimit μ 2 a L)
    (C : ℝ) (N : ℕ) : MemLp (bandDeviation a L C N) ∞ μ := by
  obtain ⟨L', hl', heq, hbd⟩ := hl.bounded_version hb
  obtain ⟨hm, hn, D, hd⟩ := shape_error_bounds hs hb hl'.1 hbd C
  have h : ShapeBounded (bandDeviation a L' C N) :=
    ⟨hm N, D, fun x => (abs_of_nonneg (hn N x)).trans_le (hd N x)⟩
  exact (h.memLp_top μ).ae_eq (error_congr_ae heq a C N)

/-- The L∞ input to the replacement operators. -/
def errorClass (hs : System μ a) (hb : Bdd a) (hl : NormLimit μ 2 a L)
    (C : ℝ) (N : ℕ) : Lp ℝ ∞ μ :=
  (error_memLp_top hs hb hl C N).toLp _

theorem errorClass_ae_eq (hs : System μ a) (hb : Bdd a) (hl : NormLimit μ 2 a L)
    (C : ℝ) (N : ℕ) : errorClass hs hb hl C N =ᵐ[μ] bandDeviation a L C N :=
  (error_memLp_top hs hb hl C N).coeFn_toLp

theorem errorClass_congr (hs : System μ a) (hb : Bdd a) (hl : NormLimit μ 2 a L)
    (hl' : NormLimit μ 2 a L') (heq : L =ᵐ[μ] L') (C : ℝ) (N : ℕ) :
    errorClass hs hb hl C N = errorClass hs hb hl' C N :=
  MemLp.toLp_congr _ _ (error_congr_ae heq a C N)

variable [IsFiniteMeasure μ]

/-- Replacement by positive integral-preserving linear contractions on L∞,
with independent inner length and countable directed parameter. The input
uses the given representative of the norm limit. -/
theorem Result.other_Linfty_atTop [Countable ι] [Nonempty ι] [IsDirectedOrder ι]
    (hr : Result μ J a L) (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    (hs : System μ a) (hb : Bdd a) (hl : NormLimit μ 2 a L) (hP : ShapeOperators μ J P)
    (C : ℝ) (hC : 1 ≤ C) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∃ B : ι,
      ∀ N ≥ R, ∀ b ≥ B, |P b (errorClass hs hb hl C N) x| < ε := by
  obtain ⟨L', hl', heq, _, h⟩ := hr.other_atTop hJ hs hb hl (hP.averages hJ)
  have hp (b : ι) (N : ℕ) :
      shapeOperatorRep P b (bandDeviation a L' C N) = ⇑(P b (errorClass hs hb hl C N)) := by
    rw [← errorClass_congr hs hb hl' hl heq]
    exact shapeOperatorRep_eq P b (error_memLp_top hs hb hl' C N)
  simpa only [hp] using h C hC

/-- The same assertion for any representatives of the outputs. Countability
allows the exceptional sets to depend on both the operator and the inner length. -/
theorem Result.other_Linfty_representatives [Countable ι] [Nonempty ι] [IsDirectedOrder ι]
    (hr : Result μ J a L) (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    (hs : System μ a) (hb : Bdd a) (hl : NormLimit μ 2 a L) (hP : ShapeOperators μ J P)
    (C : ℝ) (hC : 1 ≤ C) {F : ι → ℕ → X → ℝ}
    (hF : ∀ b N, F b N =ᵐ[μ] P b (errorClass hs hb hl C N)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∃ B : ι,
      ∀ N ≥ R, ∀ b ≥ B, |F b N x| < ε := by
  have hall : ∀ᵐ x ∂μ, ∀ b N, F b N x = P b (errorClass hs hb hl C N) x :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr (hF b)
  filter_upwards [hr.other_Linfty_atTop hJ hs hb hl hP C hC, hall] with x hx he
  simpa only [he] using hx

/-- §4.3 for the original L∞ classes, with independent operator and inner lengths. -/
theorem Result.other_Linfty (hr : Result μ J a L) (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    (hs : System μ a) (hb : Bdd a) (hl : NormLimit μ 2 a L)
    {P : ℕ → Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ} (hP : ShapeOperators μ J P)
    (C : ℝ) (hC : 1 ≤ C) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ N ≥ R, ∀ b ≥ R,
      |P b (errorClass hs hb hl C N) x| < ε := by
  filter_upwards [hr.other_Linfty_atTop hJ hs hb hl hP C hC] with x hx
  intro ε hε
  obtain ⟨R, B, h⟩ := hx ε hε
  exact ⟨max R B, fun N hN b hb' =>
    h N ((le_max_left _ _).trans hN) b ((le_max_right _ _).trans hb')⟩

/-- §4.3 for the original L∞ classes, with several independent sides. -/
theorem Result.other_Linfty_sides {κ : Type*} [Fintype κ]
    (hr : Result μ J a L) (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    (hs : System μ a) (hb : Bdd a) (hl : NormLimit μ 2 a L)
    {P : (κ → ℕ) → Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ} (hP : ShapeOperators μ J P)
    (C : ℝ) (hC : 1 ≤ C) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ N ≥ R, ∀ b : κ → ℕ, (∀ i, R ≤ b i) →
      |P b (errorClass hs hb hl C N) x| < ε := by
  filter_upwards [hr.other_Linfty_atTop hJ hs hb hl hP C hC] with x hx
  intro ε hε
  obtain ⟨R, B, h⟩ := hx ε hε
  refine ⟨max R (Finset.univ.sup B), fun N hN b hb' => h N ((le_max_left _ _).trans hN) b ?_⟩
  exact fun i => (Finset.le_sup (f := B) (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans (hb' i))

end Spatial
