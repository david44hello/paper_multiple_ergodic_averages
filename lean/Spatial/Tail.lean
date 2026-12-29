-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Spatial.Defs.Core

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace Spatial
variable {X : Type*} [MeasurableSpace X]

/-- Scalar result proved in Birkhoff.lean. G. D. Birkhoff, "Proof of the ergodic theorem" (1931),
in its nonergodic scalar form for bounded measurable real functions.
The averages start at 1. The limit is taken in its bounded measurable version. -/
def ScalarBirkhoff (μ : Measure X) : Prop :=
  ∀ (T : X → X), MeasurePreserving T μ μ →
  ∀ (b : X → ℝ) (D : ℝ), Measurable b → (∀ x, |b x| ≤ D) →
    ∃ L : X → ℝ, Measurable L ∧ (∀ x, |L x| ≤ D) ∧
      (∫ x, L x ∂μ) = (∫ x, b x ∂μ) ∧
      ∀ᵐ x ∂μ, Tendsto (fun M => avg T M b x) atTop (𝓝 (L x))

variable {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} {s : ℕ} {D : ℝ}

private lemma weakenSides {ms : List ℕ} {R r : ℕ} (h : Sides s R ms) (hr : r ≤ R) :
    Sides s r ms :=
  ⟨h.1, fun m hm => hr.trans (h.2 m hm)⟩

private lemma consSides {ms : List ℕ} {M R : ℕ} :
    Sides (s+1) R (M :: ms) ↔ R ≤ M ∧ Sides s R ms := by
  simp only [Sides, List.length_cons, Nat.succ.injEq, List.forall_mem_cons]
  exact and_left_comm

omit [MeasurableSpace X] in
private lemma tailAvgMono {f g : X → ℝ} (h : ∀ x, f x ≤ g x)
    (T : X → X) (M : ℕ) (x : X) : avg T M f x ≤ avg T M g x :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => h _)) (by positivity)

omit [MeasurableSpace X] in
private lemma tailAvgNonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x)
    (T : X → X) (M : ℕ) (x : X) : 0 ≤ avg T M f x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => h _))

/-- A countable collection of Birkhoff limits has a.e. infimum zero if the
nonnegative inputs are uniformly bounded and tend to zero a.e. For each
point and tolerance only one member of the collection is then needed. -/
private lemma tailAvgSmall (hB : ScalarBirkhoff μ) (hT : MeasurePreserving T μ μ)
    {F : ℕ → X → ℝ} (hm : ∀ R, Measurable (F R))
    (hb : ∀ R x, 0 ≤ F R x ∧ F R x ≤ D)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun R => F R x) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ᶠ M in atTop, avg T M (F R) x < ε := by
  have habs (R : ℕ) (x : X) : |F R x| ≤ D := by
    rw [abs_of_nonneg (hb R x).1]
    exact (hb R x).2
  have hint : Tendsto (fun R => ∫ x, F R x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := μ)
      (F := F) (f := fun _ => 0) (fun _ => D) (fun R => (hm R).aestronglyMeasurable)
      (integrable_const D)
      (fun R => Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (habs R x)) hc
  choose L hLm hLb hLint hLc using fun R => hB T hT (F R) D (hm R) (habs R)
  let g (x : X) : ℝ := ⨅ R, |L R x|
  have hlo (x : X) : BddBelow (Set.range (fun R => |L R x|)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨R, rfl⟩
    exact abs_nonneg _
  have hg0 : 0 ≤ g := fun _ => le_ciInf fun _ => abs_nonneg _
  have hgle (x : X) (R : ℕ) : g x ≤ |L R x| := ciInf_le (hlo x) R
  have hgm : Measurable g := Measurable.iInf fun R => (hLm R).abs
  have hgi : Integrable g μ := by
    refine (integrable_const D).mono' hgm.aestronglyMeasurable (Eventually.of_forall ?_)
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
    exact (hgle x 0).trans (hLb 0 x)
  have hzero : g =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg hg0 hgi).mp
    refine le_antisymm (ge_of_tendsto' hint ?_) (integral_nonneg hg0)
    intro R
    rw [← hLint R]
    have hi : Integrable (L R) μ :=
      (integrable_const D).mono' (hLm R).aestronglyMeasurable
        (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hLb R x))
    apply integral_mono_ae hgi hi
    filter_upwards [hLc R] with x hx
    have hpos : 0 ≤ L R x :=
      ge_of_tendsto' hx fun M => tailAvgNonneg (fun y => (hb R y).1) T M x
    exact (hgle x R).trans_eq (abs_of_nonneg hpos)
  filter_upwards [hzero, ae_all_iff.mpr hLc] with x hx hcx
  intro ε hε
  have hsmall : g x < ε := lt_of_eq_of_lt hx hε
  obtain ⟨R, hR⟩ := (ciInf_lt_iff (hlo x)).mp hsmall
  exact ⟨R, (hcx R).eventually (gt_mem_nhds (lt_of_abs_lt hR))⟩

/-- Lemma 2, first assertion. The parameters are the entries of a list of
length `s`, including the case `s = 0`. The new averaging length is independent
of them. Only positive lengths are used in the hypotheses on the family. -/
theorem ae_avg_of_sides (hB : ScalarBirkhoff μ) (hT : MeasurePreserving T μ μ)
    {b : List ℕ → X → ℝ}
    (hm : ∀ ms, Sides s 1 ms → Measurable (b ms))
    (hb : ∀ ms, Sides s 1 ms → ∀ x, 0 ≤ b ms x ∧ b ms x ≤ D)
    (hc : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ ms, Sides s R ms → |b ms x| < ε) :
    ∀ᵐ x ∂μ, Joint s (fun M ms => avg T M (b ms) x) := by
  let I (R : ℕ) := {ms : List ℕ // Sides s (R+1) ms}
  have witness (R : ℕ) : I R :=
    ⟨List.replicate s (R+1), List.length_replicate, fun _ h =>
      (List.eq_of_mem_replicate h).ge⟩
  have (R : ℕ) : Nonempty (I R) := ⟨witness R⟩
  have sides (R : ℕ) (i : I R) : Sides s 1 i.val :=
    weakenSides i.property (Nat.succ_pos R)
  let F (R : ℕ) (x : X) : ℝ := ⨆ i : I R, b i.val x
  have hFm (R : ℕ) : Measurable (F R) :=
    Measurable.iSup fun i : I R => hm i.val (sides R i)
  have hdom (R : ℕ) (i : I R) (x : X) : b i.val x ≤ F R x := by
    apply le_ciSup (f := fun j : I R => b j.val x) _ i
    refine ⟨D, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (hb _ (sides R j) x).2
  have hFb (R : ℕ) (x : X) : 0 ≤ F R x ∧ F R x ≤ D :=
    ⟨(hb _ (sides R (witness R)) x).1.trans (hdom R (witness R) x),
      ciSup_le fun i : I R => (hb _ (sides R i) x).2⟩
  have hFc : ∀ᵐ x ∂μ, Tendsto (fun R => F R x) atTop (𝓝 0) := by
    filter_upwards [hc] with x hx
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨r, hr⟩ := hx (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop r] with R hR
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hFb R x).1]
    refine lt_of_le_of_lt (ciSup_le ?_) (half_lt_self hε)
    intro i
    exact (lt_of_abs_lt (hr i.val (weakenSides i.property
      (hR.trans (Nat.le_succ R))))).le
  filter_upwards [tailAvgSmall hB hT hFm hFb hFc] with x hx
  intro ε hε
  obtain ⟨R, hR⟩ := hx ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hR
  refine ⟨max M₀ (R+1), ?_⟩
  intro M hM ms hms
  let i : I R := ⟨ms, weakenSides hms (le_max_right _ _)⟩
  rw [abs_of_nonneg (tailAvgNonneg (fun y => (hb ms (sides R i) y).1) T M x)]
  exact lt_of_le_of_lt (tailAvgMono (hdom R i) T M x)
    (hM₀ M ((le_max_left _ _).trans hM))

omit [MeasurableSpace X] in
private lemma tailAvgConst (T : X → X) {M : ℕ} (hM : 1 ≤ M) (c : ℝ) (x : X) :
    avg T M (fun _ => c) x = c := by
  have h : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  simp only [avg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ h]

omit [MeasurableSpace X] in
private lemma tailAvgDiff (T : X → X) (M : ℕ) (f g : X → ℝ) (x : X) :
    |avg T M f x - avg T M g x| ≤ avg T M (fun y => |f y - g y|) x := by
  have h : 0 ≤ (M : ℝ)⁻¹ := by positivity
  simp only [avg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h

private lemma tailAvgMeasurable (hT : Measurable T) (M : ℕ)
    {f : X → ℝ} (hf : Measurable f) : Measurable (avg T M f) := by
  unfold avg
  exact measurable_const.mul ((Finset.range M).measurable_fun_sum
    fun m _ => hf.comp (hT.iterate (m+1)))

omit [IsFiniteMeasure μ] in
private lemma tailQInterval {J : List (X → X)} (hJ : ∀ U ∈ J, MeasurePreserving U μ μ)
    {b : X → ℝ} {u v : ℝ} (hm : Measurable b) (hb : ∀ x, u ≤ b x ∧ b x ≤ v)
    {ms : List ℕ} (hms : Sides J.length 1 ms) :
    Measurable (Q J ms b) ∧ ∀ x, u ≤ Q J ms b x ∧ Q J ms b x ≤ v := by
  induction J generalizing ms with
  | nil => exact ⟨hm, hb⟩
  | cons T J ih =>
    cases ms with
    | nil => exact absurd hms.1 (Nat.zero_ne_add_one _)
    | cons M ms =>
      obtain ⟨hM, hms'⟩ := consSides.mp hms
      obtain ⟨hm', hb'⟩ := ih (fun U hU => hJ U (List.mem_cons_of_mem T hU)) hms'
      rw [Q]
      refine ⟨tailAvgMeasurable (hJ T List.mem_cons_self).measurable M hm', fun x => ?_⟩
      exact ⟨(tailAvgConst T hM u x).symm.trans_le
          (tailAvgMono (fun y => (hb' y).1) T M x),
        (tailAvgMono (fun y => (hb' y).2) T M x).trans_eq (tailAvgConst T hM v x)⟩

/-- Lemma 2, second assertion. Each new direction acts on the preceding
limit. The integral and the original uniform bound are both preserved.
No commutation or invertibility of the directions is needed. -/
theorem ae_Q_limit (hB : ScalarBirkhoff μ) {J : List (X → X)}
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    {b : X → ℝ} (hm : Measurable b) (hb : ∀ x, |b x| ≤ D) :
    ∃ L : X → ℝ, Measurable L ∧ (∀ x, |L x| ≤ D) ∧
      (∫ x, L x ∂μ) = (∫ x, b x ∂μ) ∧
      ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ ms, Sides J.length R ms →
        |Q J ms b x - L x| < ε := by
  induction J with
  | nil =>
    refine ⟨b, hm, hb, rfl, Eventually.of_forall ?_⟩
    intro x ε hε
    exact ⟨1, fun ms _ => by simpa [Q] using hε⟩
  | cons T J ih =>
    have hT := hJ T List.mem_cons_self
    have hJ' : ∀ U ∈ J, MeasurePreserving U μ μ :=
      fun U hU => hJ U (List.mem_cons_of_mem T hU)
    obtain ⟨L, hLm, hLb, hLi, hLc⟩ := ih hJ'
    obtain ⟨K, hKm, hKb, hKi, hKc⟩ := hB T hT L D hLm hLb
    let e (ms : List ℕ) (x : X) := |Q J ms b x - L x|
    have he (ms : List ℕ) (hms : Sides J.length 1 ms) :
        Measurable (e ms) ∧ ∀ x, 0 ≤ e ms x ∧ e ms x ≤ D + D := by
      obtain ⟨hqm, hqb⟩ := tailQInterval hJ' hm (fun x => abs_le.mp (hb x)) hms
      refine ⟨(hqm.sub hLm).abs, fun x => ⟨abs_nonneg _, ?_⟩⟩
      refine (abs_sub_le _ 0 _).trans ?_
      rw [sub_zero, zero_sub, abs_neg]
      exact add_le_add (abs_le.mpr (hqb x)) (hLb x)
    have hec : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ ms, Sides J.length R ms →
        |e ms x| < ε := by
      simpa only [e, abs_abs] using hLc
    have herror := ae_avg_of_sides hB hT
      (fun ms hms => (he ms hms).1) (fun ms hms => (he ms hms).2) hec
    refine ⟨K, hKm, hKb, hKi.trans hLi, ?_⟩
    filter_upwards [herror, hKc] with x hx hk
    intro ε hε
    obtain ⟨r, hr⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨k, hk'⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hk _ (half_pos hε))
    refine ⟨max r k, ?_⟩
    rintro (_ | ⟨M, ms⟩) hms
    · exact absurd hms.1 (Nat.zero_ne_add_one _)
    obtain ⟨hM, hms'⟩ := consSides.mp hms
    obtain ⟨hrM, hkM⟩ := max_le_iff.mp hM
    have hsmall := lt_of_abs_lt (hr M hrM ms (weakenSides hms' (le_max_left _ _)))
    have hlim := hk' M hkM
    rw [Real.dist_eq] at hlim
    rw [Q]
    refine (abs_sub_le _ (avg T M L x) _).trans_lt ?_
    exact (add_lt_add ((tailAvgDiff T M (Q J ms b) L x).trans_lt hsmall) hlim).trans_eq
      (add_halves ε)

private lemma splitSides {ms : List ℕ} {R : ℕ} (h : Sides (s+1) R ms) :
    R ≤ ms.headD 0 ∧ Sides s R ms.tail := by
  cases ms with
  | nil => exact absurd h.1 (Nat.zero_ne_add_one _)
  | cons M ms => exact consSides.mp h

/-- Add one outer direction to a jointly convergent nonnegative family.
Apply the first assertion to the parameter list `N :: ms`, then move the
new averaging length to the front of the spatial lengths. -/
theorem ae_joint_avg (hB : ScalarBirkhoff μ) (hT : MeasurePreserving T μ μ)
    {b : ℕ → List ℕ → X → ℝ}
    (hm : ∀ N ≥ 1, ∀ ms, Sides s 1 ms → Measurable (b N ms))
    (hb : ∀ N ≥ 1, ∀ ms, Sides s 1 ms → ∀ x, 0 ≤ b N ms x ∧ b N ms x ≤ D)
    (hc : ∀ᵐ x ∂μ, Joint s (fun N ms => b N ms x)) :
    ∀ᵐ x ∂μ, Joint (s+1) (fun N ms => avg T (ms.headD 0) (b N ms.tail) x) := by
  let f (ms : List ℕ) := b (ms.headD 0) ms.tail
  have hfc : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ ms, Sides (s+1) R ms →
      |f ms x| < ε := by
    filter_upwards [hc] with x hx
    intro ε hε
    obtain ⟨R, hR⟩ := hx ε hε
    exact ⟨R, fun ms hms => hR _ (splitSides hms).1 _ (splitSides hms).2⟩
  have havg := ae_avg_of_sides hB hT (b := f)
    (fun ms hms => hm _ (splitSides hms).1 _ (splitSides hms).2)
    (fun ms hms => hb _ (splitSides hms).1 _ (splitSides hms).2) hfc
  filter_upwards [havg] with x hx
  intro ε hε
  obtain ⟨R, hR⟩ := hx ε hε
  refine ⟨R, ?_⟩
  intro N hN ms hms
  exact hR _ (splitSides hms).1 (N :: ms.tail) (consSides.mpr ⟨hN, (splitSides hms).2⟩)

/-- Specialization to an additional outer spatial average, with the
measurability and bounds required only for the original inputs. -/
theorem ae_joint_Q_cons (hB : ScalarBirkhoff μ) (hT : MeasurePreserving T μ μ)
    {J : List (X → X)} (hJ : ∀ U ∈ J, MeasurePreserving U μ μ)
    {b : ℕ → X → ℝ}
    (hm : ∀ N ≥ 1, Measurable (b N))
    (hb : ∀ N ≥ 1, ∀ x, 0 ≤ b N x ∧ b N x ≤ D)
    (hc : ∀ᵐ x ∂μ, Joint J.length (fun N ms => Q J ms (b N) x)) :
    ∀ᵐ x ∂μ, Joint (T :: J).length (fun N ms => Q (T :: J) ms (b N) x) := by
  have he (N : ℕ) (hN : 1 ≤ N) (ms : List ℕ) (hms : Sides J.length 1 ms) :=
    tailQInterval hJ (hm N hN) (hb N hN) hms
  have havg := ae_joint_avg hB hT (b := fun N ms => Q J ms (b N))
    (fun N hN ms hms => (he N hN ms hms).1)
    (fun N hN ms hms => (he N hN ms hms).2) hc
  filter_upwards [havg] with x hx
  intro ε hε
  obtain ⟨R, hR⟩ := hx ε hε
  refine ⟨R, ?_⟩
  rintro N hN (_ | ⟨M, ms⟩) hms
  · exact absurd hms.1 (Nat.zero_ne_add_one _)
  exact hR N hN (M :: ms) hms

end Spatial
