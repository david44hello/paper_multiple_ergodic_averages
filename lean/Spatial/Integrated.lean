-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.Center
public import Spatial.Means
public import Spatial.Tail
public import Spatial.Prefix
public import Spatial.Double

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace Spatial

/-! The integrated Gram bound of §4.2. We apply the spatial limit theorem
once per block size, to the mean of the absolute values of the Gram limits. -/

variable {X : Type*}

/-- A positive-indexed square block. -/
private def gramBlock (H : ℕ) (g : ℕ → ℕ → X → ℂ) (x : X) : ℝ :=
  ((H : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, ‖g (m+1) (n+1) x‖

private lemma block_nonneg (H : ℕ) (g : ℕ → ℕ → X → ℂ) (x : X) :
    0 ≤ gramBlock H g x := by
  unfold gramBlock
  positivity

private lemma double_sum_const_le (H : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ((H : ℝ) ^ 2)⁻¹ * (∑ _m ∈ Finset.range H, ∑ _n ∈ Finset.range H, c) ≤ c := by
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← sq]
  exact mul_le_of_le_one_left hc inv_mul_le_one

private lemma block_bound {g : ℕ → ℕ → X → ℂ} (hg : ∀ m n x, ‖g m n x‖ ≤ 1)
    (H : ℕ) (x : X) : |gramBlock H g x| ≤ 1 := by
  rw [abs_of_nonneg (block_nonneg H g x)]
  refine le_trans ?_ (double_sum_const_le H zero_le_one)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => hg _ _ _) (by positivity)

private lemma Q_block (J : List (X → X)) (ms : List ℕ) (H : ℕ)
    (g : ℕ → ℕ → X → ℂ) (x : X) :
    Q J ms (gramBlock H g) x = ((H : ℝ) ^ 2)⁻¹ *
      ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H,
        Q J ms (fun y => ‖g (m+1) (n+1) y‖) x := by
  unfold gramBlock
  simp only [Means.mul, Means.sum]

/-- The finite block needs only one threshold for the entrywise errors. -/
private lemma Q_block_le {J : List (X → X)} {x : X}
    {a : ℕ → ℕ → ℕ → X → ℂ} {g : ℕ → ℕ → X → ℂ}
    (h : ∀ m n, Joint J.length
      (fun N ms => Q J ms (fun y => ‖a N m n y - g m n y‖) x))
    (H : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ N ≥ R, ∀ ms, Sides J.length R ms →
      Q J ms (gramBlock H (a N)) x ≤ Q J ms (gramBlock H g) x + δ := by
  choose r hr using fun m n => h (m+1) (n+1) δ hδ
  let I := Finset.range H
  let R := I.sup fun m => I.sup (r m)
  refine ⟨R, ?_⟩
  intro N hN ms hms
  have entry (m : ℕ) (hm : m ∈ I) (n : ℕ) (hn : n ∈ I) :
      Q J ms (fun y => ‖a N (m+1) (n+1) y‖) x ≤
        Q J ms (fun y => ‖g (m+1) (n+1) y‖) x + δ := by
    have hmn : r m n ≤ R :=
      (Finset.le_sup (f := r m) hn).trans (Finset.le_sup (f := fun i => I.sup (r i)) hm)
    have he := lt_of_abs_lt (hr m n N (hmn.trans hN) ms (Means.shrink hms hmn))
    have ht := Means.mono J ms
      (fun y => norm_le_norm_sub_add (a N (m+1) (n+1) y) (g (m+1) (n+1) y)) x
    rw [Means.add] at ht
    rw [add_comm _ δ]
    exact ht.trans (add_le_add he.le le_rfl)
  rw [Q_block, Q_block]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm =>
    Finset.sum_le_sum (entry m hm)) (by positivity : 0 ≤ ((H : ℝ) ^ 2)⁻¹)).trans ?_
  simp only [Finset.sum_add_distrib, mul_add]
  exact add_le_add le_rfl (double_sum_const_le H hδ.le)

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {j : Slot X} {rest : List (Slot X)} {J' : List (X → X)} {G : ℕ → ℕ → X → ℂ}

private lemma integral_block (hGm : ∀ m n, Measurable (G m n))
    (hG : ∀ m n x, ‖G m n x‖ ≤ 1) (H : ℕ) :
    (∫ x, gramBlock H G x ∂μ) = ((H : ℝ) ^ 2)⁻¹ *
      ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, ∫ x, ‖G (m+1) (n+1) x‖ ∂μ := by
  have hi (m n : ℕ) : Integrable (fun x => ‖G (m+1) (n+1) x‖) μ :=
    ((integrable_const (1 : ℝ)).mono' (hGm (m+1) (n+1)).aestronglyMeasurable
      (Eventually.of_forall (hG (m+1) (n+1)))).norm
  unfold gramBlock
  rw [integral_const_mul, integral_finsetSum _ (fun m _ =>
    integrable_finsetSum _ (fun n _ => hi m n))]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun m _ =>
    integral_finsetSum _ (fun n _ => hi m n))

/-- Use a nonnegative version of the spatial limit. The preservation of
the integral follows from nonnegativity along the equal-side rectangles. -/
private lemma block_limit (hB : ScalarBirkhoff μ) {J : List (X → X)}
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    (hGm : ∀ m n, Measurable (G m n)) (hG : ∀ m n x, ‖G m n x‖ ≤ 1) (H : ℕ) :
    ∃ F : X → ℝ, Measurable F ∧ (∀ x, 0 ≤ F x) ∧ Integrable F μ ∧
      (∫ x, F x ∂μ) = (∫ x, gramBlock H G x ∂μ) ∧
      ∀ᵐ x ∂μ, ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ ms, Sides J.length R ms →
        Q J ms (gramBlock H G) x ≤ F x + δ := by
  have hm : Measurable (gramBlock H G) :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ =>
      Finset.measurable_fun_sum _ fun _ _ => (hGm _ _).norm)
  obtain ⟨L, hLm, hLb, hLi, hLc⟩ := ae_Q_limit hB hJ hm (block_bound hG H)
  refine ⟨fun x => |L x|, hLm.abs, fun x => abs_nonneg _, ?_, ?_, ?_⟩
  · exact (integrable_const (1 : ℝ)).mono' hLm.abs.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hLb x)
  · refine Eq.trans (integral_congr_ae ?_) hLi
    filter_upwards [hLc] with x hx
    apply abs_of_nonneg
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨R, hR⟩ := hx δ hδ
    let ms := List.replicate J.length R
    have hms : Sides J.length R ms :=
      ⟨List.length_replicate, fun _ h => (List.eq_of_mem_replicate h).ge⟩
    exact (Means.pos J ms (block_nonneg H G) x).trans (by
      linarith only [lt_of_abs_lt (hR ms hms)])
  · filter_upwards [hLc] with x hx
    intro δ hδ
    obtain ⟨R, hR⟩ := hx δ hδ
    refine ⟨R, fun ms hms => ?_⟩
    linarith only [lt_of_abs_lt (hR ms hms), le_abs_self (L x)]

private lemma unit_sq_le {y z e : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (he : 0 ≤ e)
    (h : y ≤ e + z) : y ^ 2 ≤ z ^ 2 + 2 * e := by
  nlinarith only [sq_nonneg (y - z), mul_le_mul_of_nonneg_left h hy,
    mul_le_mul_of_nonneg_right hy' he]

omit [IsProbabilityMeasure μ] in
/-- Insert the fixed block before Jensen. Squaring costs twice the sum
of the two boundary errors since the original average lies in [0,1]. -/
private lemma finite_gram_sq (hs : System μ (j :: rest))
    (hb : ∀ l ∈ j :: rest, ∀ x, ‖l.f x‖ ≤ 1)
    (hc : ∀ T ∈ J', Function.Commute j.T T)
    {H : ℕ} (hH : 0 < H) (N M : ℕ) (ms : List ℕ)
    (hms : Sides ((j.T : X → X) :: J').length 1 (M :: ms)) (x : X) :
    (Q ((j.T : X → X) :: J') (M :: ms) (fun y => ‖A (j :: rest) N y‖) x) ^ 2 ≤
      Q ((j.T : X → X) :: J') (M :: ms)
        (gramBlock H (fun m n => A (gram j rest m n) N)) x +
      2 * (2 * (H : ℝ) / N + 2 * (H : ℝ) / M) := by
  let J := (j.T : X → X) :: J'
  let f (y : X) := ‖A (j :: rest) N y‖
  let b := gramBlock H (fun m n => A (gram j rest m n) N)
  let g (y : X) := Real.sqrt (b y)
  have hf (y : X) : f y ≤ 1 := by
    simpa only [one_pow] using Means.bound_A zero_le_one hb N y
  have hM : 0 < M := hms.2 _ List.mem_cons_self
  have hi := (abs_le.mp (Q_insert_avg hc (g := f)
    (fun y => by rw [abs_of_nonneg (norm_nonneg _)]; exact hf y) hM hH ms x)).1
  have hq : Q J (M :: ms) (avg j.T H f) x ≤
      Q J (M :: ms) (fun y => 2 * (H : ℝ) / N + g y) x :=
    Means.mono J (M :: ms) (avg_norm_A_le_gram hs hb N H) x
  rw [Means.add, Means.const J _ hms] at hq
  have hu : Q J (M :: ms) f x ≤
      (2 * (H : ℝ) / N + 2 * (H : ℝ) / M) + Q J (M :: ms) g x := by
    dsimp only [J] at hq ⊢
    linarith only [hi, hq]
  have hj : (Q J (M :: ms) g x) ^ 2 ≤ Q J (M :: ms) b x := by
    refine (Q_sq_le hms g x).trans (Means.mono J (M :: ms) ?_ x)
    intro y
    exact (Real.sq_sqrt (block_nonneg H _ y)).le
  exact (unit_sq_le (Means.pos J (M :: ms) (fun _ => norm_nonneg _) x)
    (Means.bound hms hf x) (by positivity) hu).trans (add_le_add hj le_rfl)

omit [IsProbabilityMeasure μ] in
private lemma preserving_cons (hs : System μ (j :: rest))
    (hJ : ∀ T ∈ J', MeasurePreserving T μ μ) :
    ∀ T ∈ (j.T : X → X) :: J', MeasurePreserving T μ μ := by
  intro T hT
  rcases List.mem_cons.mp hT with rfl | h
  · exact (hs.1 j List.mem_cons_self).1
  · exact hJ _ h

/-- To obtain the Gram error hypothesis from the remaining directions,
add the head direction by the bounded tail lemma. -/
theorem ae_joint_gram_cons
    (hB : ScalarBirkhoff μ) (hs : System μ (j :: rest))
    (hb : ∀ l ∈ j :: rest, ∀ x, ‖l.f x‖ ≤ 1)
    (hJ : ∀ T ∈ J', MeasurePreserving T μ μ)
    (hGm : ∀ m m', Measurable (G m m')) (hG : ∀ m m' x, ‖G m m' x‖ ≤ 1)
    (hgram : ∀ m m', ∀ᵐ x ∂μ, Joint J'.length (fun N ms =>
      Q J' ms (fun y => ‖A (gram j rest m m') N y - G m m' y‖) x)) :
    ∀ m m', ∀ᵐ x ∂μ, Joint ((j.T : X → X) :: J').length
      (fun N ms => Q ((j.T : X → X) :: J') ms
        (fun y => ‖A (gram j rest m m') N y - G m m' y‖) x) := by
  intro m n
  refine ae_joint_Q_cons hB (hs.1 _ List.mem_cons_self).1 hJ
    (b := fun N y => ‖A (gram j rest m n) N y - G m n y‖) (D := 2) ?_ ?_ (hgram m n)
  · exact fun N _ => ((Means.meas_A (gram_system hs m n) N).sub (hGm m n)).norm
  · intro N _ x
    have hu : ‖A (gram j rest m n) N x‖ ≤ 1 := by
      simpa only [one_pow] using Means.bound_A zero_le_one (gram_unit hb m n) N x
    exact ⟨norm_nonneg _, (norm_sub_le _ _).trans
      ((add_le_add hu (hG m n x)).trans_eq (by norm_num))⟩

/-- For each fixed positive block length the square of the spatial mean is
eventually bounded, up to any positive tolerance, by a nonnegative function
with integral exactly the corresponding mean of the Gram L¹ norms. -/
theorem integrated_gram_bound
    (hB : ScalarBirkhoff μ) (hs : System μ (j :: rest))
    (hb : ∀ l ∈ j :: rest, ∀ x, ‖l.f x‖ ≤ 1)
    (hJ : ∀ T ∈ J', MeasurePreserving T μ μ)
    (hc : ∀ T ∈ J', Function.Commute j.T T)
    (hGm : ∀ m m', Measurable (G m m')) (hG : ∀ m m' x, ‖G m m' x‖ ≤ 1)
    (hgram : ∀ m m', ∀ᵐ x ∂μ, Joint ((j.T : X → X) :: J').length
      (fun N ms => Q ((j.T : X → X) :: J') ms
        (fun y => ‖A (gram j rest m m') N y - G m m' y‖) x)) :
    ∃ F : ℕ → X → ℝ, (∀ H, Measurable (F H)) ∧ (∀ H x, 0 ≤ F H x) ∧
      (∀ H, Integrable (F H) μ) ∧
      (∀ H : ℕ, (∫ x, F H x ∂μ) = ((H : ℝ) ^ 2)⁻¹ *
        ∑ m ∈ Finset.range H, ∑ m' ∈ Finset.range H, ∫ x, ‖G (m+1) (m'+1) x‖ ∂μ) ∧
      ∀ H : ℕ, 0 < H → ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε →
        ∃ R : ℕ, ∀ N ≥ R, ∀ ms, Sides ((j.T : X → X) :: J').length R ms →
          (Q ((j.T : X → X) :: J') ms (fun y => ‖A (j :: rest) N y‖) x) ^ 2 ≤ F H x + ε := by
  let J := (j.T : X → X) :: J'
  let a (N m n : ℕ) := A (gram j rest m n) N
  choose F hm hn hi he hq using block_limit hB (preserving_cons hs hJ) hGm hG
  refine ⟨F, hm, hn, hi, fun H => (he H).trans (integral_block hGm hG H), ?_⟩
  intro H hH
  have hg : ∀ᵐ x ∂μ, ∀ m n, Joint J.length
      (fun N ms => Q J ms (fun y => ‖a N m n y - G m n y‖) x) :=
    ae_all_iff.mpr fun m => ae_all_iff.mpr (hgram m)
  filter_upwards [hq H, hg] with x hx hxg
  intro ε hε
  have hδ : 0 < ε / 6 := by positivity
  obtain ⟨r, hr⟩ := hx _ hδ
  obtain ⟨k, hk⟩ := Q_block_le (a := a) (g := G) (J := J) hxg H hδ
  have ht : Tendsto (fun L : ℕ => 2 * (H : ℝ) / L) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  obtain ⟨l, hl⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  refine ⟨max (max 1 l) (max k r), ?_⟩
  rintro N hN (_ | ⟨M, ms⟩) hms
  · exact absurd hms.1 (Nat.zero_ne_add_one _)
  have hM := hms.2 M List.mem_cons_self
  refine (finite_gram_sq hs hb hc hH N M ms (Means.shrink hms (by omega)) x).trans ?_
  have h₁ := hk N (by omega) (M :: ms) (Means.shrink hms (by omega))
  have h₂ := hr (M :: ms) (Means.shrink hms (by omega))
  have h₃ := hl N (by omega)
  have h₄ := hl M (by omega)
  dsimp only [J, a] at h₁ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄]

/-- Vanishing double means of the Gram L¹ norms force joint convergence
of the spatial means of the original absolute averages. -/
theorem ae_joint_of_gram
    (hB : ScalarBirkhoff μ) (hs : System μ (j :: rest))
    (hb : ∀ l ∈ j :: rest, ∀ x, ‖l.f x‖ ≤ 1)
    (hJ : ∀ T ∈ J', MeasurePreserving T μ μ)
    (hc : ∀ T ∈ J', Function.Commute j.T T)
    (hGm : ∀ m m', Measurable (G m m')) (hG : ∀ m m' x, ‖G m m' x‖ ≤ 1)
    (hgram : ∀ m m', ∀ᵐ x ∂μ, Joint ((j.T : X → X) :: J').length
      (fun N ms => Q ((j.T : X → X) :: J') ms
        (fun y => ‖A (gram j rest m m') N y - G m m' y‖) x))
    (hvanish : Tendsto (fun H : ℕ => ((H : ℝ) ^ 2)⁻¹ *
      ∑ m ∈ Finset.range H, ∑ m' ∈ Finset.range H, ∫ x, ‖G (m+1) (m'+1) x‖ ∂μ)
        atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Joint ((j.T : X → X) :: J').length
      (fun N ms => Q ((j.T : X → X) :: J') ms (fun y => ‖A (j :: rest) N y‖) x) := by
  obtain ⟨F, hm, hn, hi, he, hbound⟩ :=
    integrated_gram_bound hB hs hb hJ hc hGm hG hgram
  have hint : Tendsto (fun H => ∫ x, F H x ∂μ) atTop (𝓝 0) := by
    simp_rw [he]
    exact hvanish
  exact ae_joint_of_sq_integral_bounds
    (y := fun N ms => Q ((j.T : X → X) :: J') ms (fun y => ‖A (j :: rest) N y‖))
    (fun N ms => Means.meas_Q (preserving_cons hs hJ) ms (Means.meas_A hs N).norm)
    (fun N ms x => Means.pos _ _ (fun _ => norm_nonneg _) x) hm hn hi hint hbound

/-- The joint upper limit of the spatial mean of the absolute averages,
using tails in which every length is at least `R+1`. -/
def normALimsup (a : List (Slot X)) (J : List (X → X)) (x : X) : ℝ :=
  ⨅ R : ℕ, ⨆ p : {p : ℕ × List ℕ // R+1 ≤ p.1 ∧ Sides J.length (R+1) p.2},
    Q J p.val.2 (fun y => ‖A a p.val.1 y‖) x

private lemma integral_sq_limsup_le {a : List (Slot X)} {J : List (X → X)}
    (hs : System μ a) (hb : ∀ l ∈ a, ∀ x, ‖l.f x‖ ≤ 1)
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) {F : X → ℝ}
    (hF : ∀ x, 0 ≤ F x) (hi : Integrable F μ)
    (hbound : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ N ≥ R, ∀ ms,
      Sides J.length R ms → (Q J ms (fun y => ‖A a N y‖) x) ^ 2 ≤ F x + ε) :
    (∫ x, (normALimsup a J x) ^ 2 ∂μ) ≤ ∫ x, F x ∂μ := by
  let I (R : ℕ) := {p : ℕ × List ℕ // R+1 ≤ p.1 ∧ Sides J.length (R+1) p.2}
  let w (R : ℕ) : I R :=
    ⟨(R+1, List.replicate J.length (R+1)), le_rfl,
      List.length_replicate, fun _ h => (List.eq_of_mem_replicate h).ge⟩
  have (R : ℕ) : Nonempty (I R) := ⟨w R⟩
  let u (R : ℕ) (p : I R) := Q J p.val.2 (fun y => ‖A a p.val.1 y‖)
  let t (R : ℕ) (x : X) := ⨆ p : I R, u R p x
  have hu (R : ℕ) (p : I R) (x : X) : 0 ≤ u R p x ∧ u R p x ≤ 1 := by
    refine ⟨Means.pos J _ (fun _ => norm_nonneg _) x, ?_⟩
    refine Means.bound (Means.shrink p.property.2 (Nat.succ_pos R)) (fun y => ?_) x
    simpa only [one_pow] using Means.bound_A zero_le_one hb p.val.1 y
  have ht (R : ℕ) (x : X) : 0 ≤ t R x ∧ t R x ≤ 1 := by
    refine ⟨(hu R (w R) x).1.trans ?_, ciSup_le fun p => (hu R p x).2⟩
    apply le_ciSup (f := fun p : I R => u R p x) _ (w R)
    refine ⟨1, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (hu R p x).2
  have hle (x : X) (R : ℕ) : normALimsup a J x ≤ t R x := by
    apply ciInf_le (f := fun r => t r x) _ R
    refine ⟨0, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact (ht r x).1
  have hz (x : X) : 0 ≤ normALimsup a J x := le_ciInf fun R => (ht R x).1
  have hm : Measurable (normALimsup a J) :=
    Measurable.iInf fun R => Measurable.iSup fun p : I R =>
      Means.meas_Q hJ p.val.2 (Means.meas_A hs p.val.1).norm
  have hzi : Integrable (fun x => (normALimsup a J x) ^ 2) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall ?_)
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hz x) ((hle x 0).trans (ht 0 x).2)
  refine integral_mono_ae hzi hi ?_
  filter_upwards [hbound] with x hx
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R, hR⟩ := hx ε hε
  have hpos := add_nonneg (hF x) hε.le
  apply (Real.le_sqrt (hz x) hpos).mp
  refine (hle x R).trans (ciSup_le fun p => (Real.le_sqrt (hu R p x).1 hpos).mpr ?_)
  exact hR p.val.1 (Nat.le_of_succ_le p.property.1) p.val.2
    (Means.shrink p.property.2 (Nat.le_succ R))

/-- The integrated squared limsup estimate in §4.2, for every fixed
positive block length and with no relation between the diverging lengths. -/
theorem integral_sq_limsup_le_gram
    (hB : ScalarBirkhoff μ) (hs : System μ (j :: rest))
    (hb : ∀ l ∈ j :: rest, ∀ x, ‖l.f x‖ ≤ 1)
    (hJ : ∀ T ∈ J', MeasurePreserving T μ μ)
    (hc : ∀ T ∈ J', Function.Commute j.T T)
    (hGm : ∀ m m', Measurable (G m m')) (hG : ∀ m m' x, ‖G m m' x‖ ≤ 1)
    (hgram : ∀ m m', ∀ᵐ x ∂μ, Joint ((j.T : X → X) :: J').length
      (fun N ms => Q ((j.T : X → X) :: J') ms
        (fun y => ‖A (gram j rest m m') N y - G m m' y‖) x))
    (H : ℕ) (hH : 0 < H) :
    (∫ x, (normALimsup (j :: rest) ((j.T : X → X) :: J') x) ^ 2 ∂μ) ≤
      ((H : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range H, ∑ m' ∈ Finset.range H,
        ∫ x, ‖G (m+1) (m'+1) x‖ ∂μ := by
  obtain ⟨F, _, hn, hi, he, hbound⟩ :=
    integrated_gram_bound hB hs hb hJ hc hGm hG hgram
  exact (integral_sq_limsup_le hs hb (preserving_cons hs hJ) (hn H) (hi H)
    (hbound H hH)).trans_eq (he H)

end Spatial
