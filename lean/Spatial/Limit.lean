-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Means
public import Spatial.NormFromCauchy
public import Spatial.Mesh
public import Spatial.Tail
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

universe u
variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {J : List (X → X)}
    {a : List (Slot X)} {L : X → ℂ}

theorem NormLimit.subseq {p : ℝ≥0∞} (hp : p ≠ 0) (hl : NormLimit μ p a L) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ,
    Tendsto (fun i => A a (ns i) x) atTop (𝓝 (L x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (f := A a) (g := L) (μ := μ) hp hl.2.2).exists_seq_tendsto_ae

/-- For fixed spatial lengths the sum has only finitely many terms. Pass to
the same subsequence at all starting points, simultaneously for all lengths. -/
theorem SpatialCauchy.limit (hc : SpatialCauchy μ J (A a))
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hL : NormLimit μ 2 a L) :
    ∀ᵐ x ∂μ, Joint J.length fun N ms => Q J ms (fun y => ‖A a N y - L y‖) x := by
  obtain ⟨ns,hns,hsub⟩ := hL.subseq (by norm_num)
  have hq : ∀ᵐ x ∂μ, ∀ N : ℕ, ∀ ms : List ℕ, Tendsto
      (fun i => Q J ms (fun y => ‖A a N y - A a (ns i) y‖) x) atTop
      (𝓝 (Q J ms (fun y => ‖A a N y - L y‖) x)) := by
    refine ae_all_iff.2 fun N => ae_all_iff.2 fun ms =>
      Means.tendsto_Q hJ (f := fun i y => ‖A a N y - A a (ns i) y‖) ?_ ms
    filter_upwards [hsub] with y hy
    exact (tendsto_const_nhds.sub hy).norm
  filter_upwards [hc,hq] with x hx hqx
  intro ε hε
  obtain ⟨R,hR⟩ := hx (ε/2) (half_pos hε)
  refine ⟨R, fun N hN ms hm => ?_⟩
  dsimp only
  rw [abs_of_nonneg (Means.pos J ms (fun _ => norm_nonneg _) x)]
  refine lt_of_le_of_lt (le_of_tendsto (hqx N ms) ?_) (half_lt_self hε)
  filter_upwards [hns.tendsto_atTop.eventually (eventually_ge_atTop R)] with i hi
  exact (hR N hN _ hi ms hm).le

theorem SpatialCauchy.result (hc : SpatialCauchy μ J (A a))
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (ha : Bdd a) (hL : NormLimit μ 2 a L) :
    Result μ J a L :=
  result_of_joint_mesh ha (hc.limit hJ hL)

theorem rect_of_stage {s r : ℕ} (hs : Stage.{u} s r) :
    Rect.{u} s r := by
  intro X _ μ _ j a hj ha hsys hb
  have hsub : j ⊆ j ++ a := fun _ h => List.mem_append_left _ h
  have hJ := Means.mp (Means.subsys hsys hsub)
  have hc := hs μ j a hj ha hsys hb
  obtain ⟨L,hL⟩ := normLimit_of_spatialCauchy hJ hsys hb hc
  exact ⟨L, hL, hc.result hJ hb hL⟩

/-- Replace a representative on a null set to retain a pointwise bound. -/
theorem bounded_limit {D : ℝ} (hD : 0 ≤ D) (hb : ∀ n x, ‖A a n x‖ ≤ D)
    (hL : NormLimit μ 2 a L) :
    ∃ L' : X → ℂ, NormLimit μ 2 a L' ∧ (∀ x, ‖L' x‖ ≤ D) ∧ L' =ᵐ[μ] L := by
  obtain ⟨ns,_,hsub⟩ := hL.subseq (by norm_num)
  let L' : X → ℂ := fun x => if ‖L x‖ ≤ D then L x else 0
  have heq : L' =ᵐ[μ] L := by
    filter_upwards [hsub] with x hx
    exact ite_eq_left (le_of_tendsto hx.norm (Eventually.of_forall fun i => hb (ns i) x))
  have hmeas : Measurable L' :=
    hL.1.ite (measurableSet_le hL.1.norm measurable_const) measurable_const
  refine ⟨L', ⟨hmeas, hL.2.1.ae_eq heq.symm, ?_⟩, ?_, heq⟩
  · refine hL.2.2.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae ?_)
    filter_upwards [heq] with x hx
    exact congrArg (A a n x - ·) hx.symm
  · intro x
    dsimp [L']
    split
    · assumption
    · simpa using hD

theorem SpatialCauchy.of_joint {u : ℕ → X → ℂ}
    (h : ∀ᵐ x ∂μ, Joint J.length fun N ms => Q J ms (fun y => ‖u N y - L y‖) x) :
    SpatialCauchy μ J u := by
  filter_upwards [h] with x hx
  intro ε hε
  obtain ⟨R,hR⟩ := hx (ε/2) (half_pos hε)
  refine ⟨R, fun n hn m hm ms hs => ?_⟩
  calc
    _ ≤ Q J ms (fun y => ‖u n y - L y‖ + ‖u m y - L y‖) x :=
      Means.mono J ms (fun y => by
        simpa only [dist_eq_norm] using dist_triangle_right (u n y) (u m y) (L y)) x
    _ = _ := Means.add J ms _ _ x
    _ < ε := (add_lt_add (lt_of_le_of_lt (le_abs_self _) (hR n hn ms hs))
      (lt_of_le_of_lt (le_abs_self _) (hR m hm ms hs))).trans_eq (add_halves ε)

theorem SpatialCauchy.extra [IsProbabilityMeasure μ] (hB : ScalarBirkhoff μ)
    {T : X → X} (hT : MeasurePreserving T μ μ)
    (hJ : ∀ U ∈ J, MeasurePreserving U μ μ)
    (hs : System μ a) (hb : Bdd a) (hc : SpatialCauchy μ J (A a)) :
    SpatialCauchy μ (T :: J) (A a) := by
  obtain ⟨L,hL⟩ := normLimit_of_spatialCauchy hJ hs hb hc
  obtain ⟨D,hD⟩ := hb
  let R := max 1 D
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left ..)
  have ha := Means.bound_A hR (a := a) (fun i hi y => (hD i hi y).trans (le_max_right ..))
  obtain ⟨G,hG,hg,_⟩ := bounded_limit (pow_nonneg hR _) ha hL
  refine SpatialCauchy.of_joint (L := G)
    (ae_joint_Q_cons hB hT hJ (D := R^a.length + R^a.length)
      (fun n _ => ((Means.meas_A hs n).sub hG.1).norm)
      (fun n _ x => ⟨norm_nonneg _, ?_⟩) (hc.limit hJ hG))
  exact (norm_sub_le _ _).trans (add_le_add (ha n x) (hg x))

end Spatial
