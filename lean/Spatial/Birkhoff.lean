-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Dynamics.BirkhoffSum.NormedSpace
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Spatial.Defs.Core
public import Spatial.Tail

/-!
# Bounded scalar Birkhoff theorem

The upper limit `U` of the averages is invariant. For each `ε > 0`, the function
`g - (U - ε)` has a positive partial sum along every orbit. The maximal ergodic
theorem therefore bounds the integral of `U - ε` by that of `g`. Letting `ε`
decrease to zero and repeating the argument for `-g` gives the two integral
inequalities that force the upper and lower limits to agree almost everywhere.
We shift the input once to match the indexing convention of `Spatial.avg`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace Spatial

variable {X : Type*} {T : X → X} {g : X → ℝ} {D : ℝ}

private def upperAvg (T : X → X) (g : X → ℝ) (x : X) : ℝ :=
  limsup (fun n => birkhoffAverage ℝ T g n x) atTop

private lemma avg_bounds (hg : ∀ x, |g x| ≤ D) (T : X → X) (x : X) :
    (∀ᶠ n in atTop, -D ≤ birkhoffAverage ℝ T g n x) ∧
      (∀ᶠ n in atTop, birkhoffAverage ℝ T g n x ≤ D) := by
  suffices h : ∀ᶠ n in atTop, |birkhoffAverage ℝ T g n x| ≤ D from
    ⟨h.mono fun _ hn => (abs_le.mp hn).1, h.mono fun _ hn => (abs_le.mp hn).2⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
    inv_mul_le_iff₀ (Nat.cast_pos.mpr hn), birkhoffSum]
  calc
    _ ≤ ∑ _k ∈ Finset.range n, D :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => hg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma limsup_eq_of_sub_tendsto_zero {u v : ℕ → ℝ}
    (hlo : IsBoundedUnder (· ≥ ·) atTop u) (hhi : IsBoundedUnder (· ≤ ·) atTop u)
    (h : Tendsto (v - u) atTop (𝓝 0)) : limsup v atTop = limsup u atTop := by
  have h₁ := limsup_add_le h.isBoundedUnder_ge h.isBoundedUnder_le hlo.isCoboundedUnder_le hhi
  have h₂ := le_limsup_add hhi hlo.isCoboundedUnder_le h.isBoundedUnder_le h.isBoundedUnder_ge
  rw [sub_add_cancel, h.limsup_eq, zero_add] at h₁
  rw [add_comm u, sub_add_cancel, h.liminf_eq, add_zero] at h₂
  exact le_antisymm h₁ h₂

private lemma upperAvg_invariant (hg : ∀ x, |g x| ≤ D) (T : X → X) :
    upperAvg T g ∘ T = upperAvg T g := by
  have h : Bornology.IsBounded (Set.range g) :=
    (isCompact_Icc (a := -D) (b := D)).isBounded.subset
      (Set.range_subset_iff.mpr fun x => abs_le.mp (hg x))
  funext x
  obtain ⟨hlo, hhi⟩ := avg_bounds hg T x
  exact limsup_eq_of_sub_tendsto_zero ⟨-D, hlo⟩ ⟨D, hhi⟩
    (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ h T x)

/-- Every orbit has a positive partial sum after subtracting an invariant
function lying strictly below its upper average. -/
private lemma positive_sums (hg : ∀ x, |g x| ≤ D) {v : X → ℝ}
    (hv : v ∘ T = v) (hlt : ∀ x, v x < upperAvg T g x) :
    {x | 0 < birkhoffSumSup T (g - v) x} = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  have hlo := isBoundedUnder_of_eventually_ge (avg_bounds hg T x).1
  have hfreq := frequently_lt_of_lt_limsup hlo.isCoboundedUnder_le (hlt x)
  obtain ⟨n, hn, hn0⟩ := (hfreq.and_eventually (eventually_ne_atTop 0)).exists
  have hpos : 0 < birkhoffAverage ℝ T (g - v) n x := by
    rw [birkhoffAverage_sub_apply, birkhoffAverage_apply_of_comp_eq ℝ hv
      (Nat.cast_ne_zero.mpr hn0)]
    exact sub_pos.mpr hn
  change 0 < birkhoffSumSup T (g - v) x
  rw [birkhoffSumSup, lt_iSup_iff]
  refine ⟨n, EReal.coe_pos.mpr ?_⟩
  rw [birkhoffAverage, smul_eq_mul] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private lemma upperAvg_spec (hT : MeasurePreserving T μ μ) (hm : Measurable g)
    (hg : ∀ x, |g x| ≤ D) :
    Measurable (upperAvg T g) ∧ (∀ x, |upperAvg T g x| ≤ D) ∧
      Integrable (upperAvg T g) μ ∧ (∫ x, upperAvg T g x ∂μ) ≤ ∫ x, g x ∂μ := by
  have hUm : Measurable (upperAvg T g) :=
    Measurable.limsup fun _ => measurable_birkhoffAverage hT.measurable hm
  have hUb (x : X) : |upperAvg T g x| ≤ D := by
    obtain ⟨hlo, hhi⟩ := avg_bounds hg T x
    exact abs_le.mpr ⟨le_limsup_of_frequently_le hlo.frequently
      (isBoundedUnder_of_eventually_le hhi),
      limsup_le_of_le (isBoundedUnder_of_eventually_ge hlo).isCoboundedUnder_le hhi⟩
  have hUi : Integrable (upperAvg T g) μ :=
    (integrable_const D).mono' hUm.aestronglyMeasurable
      (ae_of_all μ fun x => (Real.norm_eq_abs _).trans_le (hUb x))
  have hgi : Integrable g μ :=
    (integrable_const D).mono' hm.aestronglyMeasurable
      (ae_of_all μ fun x => (Real.norm_eq_abs _).trans_le (hg x))
  refine ⟨hUm, hUb, hUi, ?_⟩
  have hlim : Tendsto (fun ε : ℝ => (∫ x, upperAvg T g x ∂μ) - μ.real Set.univ * ε)
      (𝓝[>] 0) (𝓝 ((∫ x, upperAvg T g x ∂μ) - μ.real Set.univ * 0)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousWithinAt
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let v := fun x => upperAvg T g x - ε
  have hv : v ∘ T = v :=
    funext fun x => congrArg (· - ε) (congrFun (upperAvg_invariant hg T) x)
  have hvi : Integrable v μ := hUi.sub (integrable_const ε)
  have h := setIntegral_birkhoffSumSup_nonneg μ hT (hgi.sub hvi)
  rw [positive_sums hg hv (fun _ => sub_lt_self _ hε), setIntegral_univ] at h
  change 0 ≤ ∫ x, g x - (upperAvg T g x - ε) ∂μ at h
  rw [integral_sub hgi hvi, integral_sub hUi (integrable_const ε),
    integral_const, smul_eq_mul] at h
  exact sub_nonneg.mp h

/-- Birkhoff's pointwise ergodic theorem for bounded real observables on a
finite measure space, with the averages starting at the first iterate. -/
theorem scalarBirkhoff (μ : Measure X) [IsFiniteMeasure μ] : ScalarBirkhoff μ := by
  intro T hT b D hm hb
  let g := b ∘ T
  have hg (x : X) : |g x| ≤ D := hb (T x)
  have hgm : Measurable g := hm.comp hT.measurable
  obtain ⟨hUm, hUb, hUi, hU⟩ := upperAvg_spec hT hgm hg
  obtain ⟨_, _, hNi, hN⟩ := upperAvg_spec hT hgm.neg
    (D := D) (fun x => by simpa only [Pi.neg_apply, abs_neg] using hg x)
  let L := fun x => liminf (fun n => birkhoffAverage ℝ T g n x) atTop
  have hneg : upperAvg T (-g) = -L := by
    funext x
    obtain ⟨hlo, hhi⟩ := avg_bounds hg T x
    simpa only [upperAvg, L, birkhoffAverage_neg_apply, Pi.neg_apply, zero_sub] using
      limsup_const_sub atTop (fun n => birkhoffAverage ℝ T g n x) 0
        (isBoundedUnder_of_eventually_le hhi).isCoboundedUnder_ge
        (isBoundedUnder_of_eventually_ge hlo)
  rw [hneg] at hNi hN
  have hLi : Integrable L μ := by simpa only [neg_neg] using hNi.neg
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff] at hN
  have hle : L ≤ upperAvg T g := by
    intro x
    obtain ⟨hlo, hhi⟩ := avg_bounds hg T x
    exact liminf_le_limsup ⟨D, hhi⟩ ⟨-D, hlo⟩
  have hmono := integral_mono hLi hUi hle
  have heq := (integral_eq_iff_of_ae_le hLi hUi (ae_of_all μ hle)).mp
    (le_antisymm hmono (hU.trans hN))
  refine ⟨upperAvg T g, hUm, hUb, (le_antisymm hU (hN.trans hmono)).trans ?_, ?_⟩
  · change (∫ x, b (T x) ∂μ) = ∫ x, b x ∂μ
    rw [← integral_map hT.aemeasurable hm.aestronglyMeasurable, hT.map_eq]
  · filter_upwards [heq] with x hx
    obtain ⟨hlo, hhi⟩ := avg_bounds hg T x
    have hc : Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 (upperAvg T g x)) :=
      tendsto_of_liminf_eq_limsup hx rfl ⟨D, hhi⟩ ⟨-D, hlo⟩
    simpa only [avg, birkhoffAverage, smul_eq_mul, birkhoffSum, g, Function.comp_apply,
      Function.iterate_succ_apply'] using hc

end Spatial
