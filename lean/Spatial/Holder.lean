-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.HolderNorm
public import Spatial.HolderTransfer

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

open Holder

variable [IsProbabilityMeasure μ]

/-- Unbounded transfer for any chosen measurable representative of the L¹ limit.
The bounded result is only required for systems with the given slot counts. -/
theorem holder_result (hfava : HolderFava μ)
    (J a : List (Slot X)) (hlim : LimitAt μ (J ++ a).length) (hb : HolderBounded μ J.length a.length)
    (hs : System μ (J ++ a)) (p : Fin (J ++ a).length → ℝ≥0∞)
    (hp : ∑ i, (p i).toReal⁻¹ ≤ 1)
    (hi : ∀ i, HolderInput μ (holderDim J.length i.val) (p i) ((J ++ a).get i).f)
    {L : X → ℂ} (hL : NormLimit μ 1 (J ++ a) L) :
    Result μ (dirs J) (J ++ a) L := by
  obtain ⟨D, hd, hinf⟩ := infinity_bound hi
  choose l hl hr using trunc_limit J a hlim hb hs
  intro C hC
  filter_upwards [majorant_uniform hfava hs hi hd,
    ae_all_iff.mpr (fun B => limit_transfer (dirs_mp hs) hL (hl B)),
    ae_all_iff.mpr (fun B => hr B C hC)] with x hu hv hw
  exact joint_of_trunc hC hp (fun i => (hi i).1) hd hinf hu hv hw

/-- Theorem 3, simultaneous truncation. The finite logarithmic moments
here use log⁺(|f|^p). See `holder_unbounded_log` for log⁺|f|. -/
theorem holder_unbounded (hfava : HolderFava μ)
    (J a : List (Slot X)) (hlim : LimitAt μ (J ++ a).length) (hb : HolderBounded μ J.length a.length)
    (hs : System μ (J ++ a)) (p : Fin (J ++ a).length → ℝ≥0∞)
    (hp : ∑ i, (p i).toReal⁻¹ ≤ 1)
    (hi : ∀ i, HolderInput μ (holderDim J.length i.val) (p i) ((J ++ a).get i).f) :
    ∃ L, NormLimit μ 1 (J ++ a) L ∧ Result μ (dirs J) (J ++ a) L := by
  obtain ⟨L, hL⟩ := norm_limit hlim hs hp hi
  exact ⟨L, hL, holder_result hfava J a hlim hb hs p hp hi hL⟩

/-- The paper's normalization of the finite logarithmic moment. -/
def HolderLogInput (μ : Measure X) (d : ℕ) (p : ℝ≥0∞) (f : X → ℂ) : Prop :=
  1 ≤ p ∧ if p = ∞ then ∃ D : ℝ, ∀ x, ‖f x‖ ≤ D
  else Integrable (fun x =>
    ‖f x‖ ^ p.toReal * (1 + max (Real.log ‖f x‖) 0) ^ (d - 1)) μ

lemma Holder.moment_power_le (d : ℕ) {u z : ℝ} (hu : 1 ≤ u) (hz : 0 ≤ z) :
    holderMoment d (z ^ u) ≤
      u ^ (d - 1) * (z ^ u * (1 + max (Real.log z) 0) ^ (d - 1)) := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  rcases hz.eq_or_lt with h | h
  · simp [← h, Real.zero_rpow hu0.ne', holderMoment]
  have hlog : max (Real.log (z ^ u)) 0 ≤ u * max (Real.log z) 0 := by
    rw [Real.log_rpow h]
    exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hu0.le)
      (mul_nonneg hu0.le (le_max_right _ _))
  have hle : 1 + max (Real.log (z ^ u)) 0 ≤ u * (1 + max (Real.log z) 0) := by
    rw [mul_add, mul_one]
    exact add_le_add hu hlog
  unfold holderMoment
  rw [mul_left_comm (u ^ _), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) (by positivity)

omit [IsProbabilityMeasure μ] in
lemma HolderLogInput.input {d : ℕ} {p : ℝ≥0∞} {f : X → ℂ}
    (hi : HolderLogInput μ d p f) (hm : Measurable f) : HolderInput μ d p f := by
  obtain ⟨hp, hi⟩ := hi
  refine ⟨hp, ?_⟩
  by_cases ht : p = ∞
  · simpa [ht] using hi
  simp only [ht, ↓reduceIte] at hi ⊢
  have hu : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  refine (hi.const_mul (p.toReal ^ (d - 1))).mono'
    (meas_moment d (hm.norm.pow measurable_const)).aestronglyMeasurable ?_
  filter_upwards with x
  have hz : 0 ≤ ‖f x‖ ^ p.toReal := by positivity
  rw [Real.norm_of_nonneg (hz.trans (le_moment d hz))]
  exact moment_power_le d hu (norm_nonneg _)

/-- Theorem 3 with the paper's exact logarithmic integrability assumption. -/
theorem holder_unbounded_log (hfava : HolderFava μ)
    (J a : List (Slot X)) (hlim : LimitAt μ (J ++ a).length) (hb : HolderBounded μ J.length a.length)
    (hs : System μ (J ++ a)) (p : Fin (J ++ a).length → ℝ≥0∞)
    (hp : ∑ i, (p i).toReal⁻¹ ≤ 1)
    (hi : ∀ i, HolderLogInput μ (holderDim J.length i.val) (p i) ((J ++ a).get i).f) :
    ∃ L, NormLimit μ 1 (J ++ a) L ∧ Result μ (dirs J) (J ++ a) L :=
  holder_unbounded hfava J a hlim hb hs p hp fun i =>
    (hi i).input (hs.1 _ ((J ++ a).get_mem i)).2

namespace Holder

/-- Any positive gap between exponents absorbs a fixed logarithmic loss. -/
lemma absorb_log {q u : ℝ} (hq : 0 < q) (hu : q < u) (n : ℕ) :
    ∃ K : ℝ, ∀ z : ℝ, 0 ≤ z →
      z ^ q * (1 + max (Real.log z) 0) ^ n ≤ 1 + K * z ^ u := by
  let b := (u - q) / ((n : ℝ) + 1)
  have hb : 0 < b := div_pos (sub_pos.mpr hu) (by positivity)
  have hbu : q + b * n ≤ u := by
    have h : b * ((n : ℝ) + 1) = u - q := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨(1 + b⁻¹) ^ n, fun z hz => ?_⟩
  rcases le_total z 1 with h | h
  · rw [max_eq_right (Real.log_nonpos hz h), add_zero, one_pow, mul_one]
    exact (Real.rpow_le_one hz h hq.le).trans (le_add_of_nonneg_right (by positivity))
  have hpos : 0 < z := zero_lt_one.trans_le h
  have hl : 1 + max (Real.log z) 0 ≤ (1 + b⁻¹) * z ^ b := by
    rw [add_mul, one_mul, mul_comm b⁻¹, ← div_eq_mul_inv]
    exact add_le_add (Real.one_le_rpow h hb.le)
      (max_le (Real.log_le_rpow_div hz hb) (by positivity))
  calc
    _ ≤ z ^ q * ((1 + b⁻¹) * z ^ b) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl n) (by positivity)
    _ = (1 + b⁻¹) ^ n * z ^ (q + b * n) := by
      rw [mul_pow, Real.rpow_add hpos, Real.rpow_mul_natCast hz, mul_left_comm]
    _ ≤ (1 + b⁻¹) ^ n * z ^ u :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h hbu) (by positivity)
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

lemma lower_input {p : ℝ≥0∞} {f : X → ℂ} (hp : 1 ≤ p)
    (hm : Measurable f) (hf : MemLp f p μ) (d : ℕ)
    {w : ℝ} (hw : p.toReal⁻¹ < w) (hw1 : w ≤ 1) :
    HolderInput μ d (ENNReal.ofReal w⁻¹) f := by
  have hw0 : 0 < w := lt_of_le_of_lt (by positivity) hw
  have hq : 0 < w⁻¹ := by positivity
  have hq1 := (one_le_inv₀ hw0).mpr hw1
  have hed : ∃ u : ℝ, w⁻¹ < u ∧ Integrable (fun x => ‖f x‖ ^ u) μ := by
    by_cases ht : p = ∞
    · refine ⟨w⁻¹ + 1, by linarith, ?_⟩
      have hle : ENNReal.ofReal (w⁻¹ + 1) ≤ p := by simp [ht]
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ w⁻¹ + 1)] using
        (hf.mono_exponent hle).integrable_norm_rpow'
    · have hp0 := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
      exact ⟨p.toReal, (inv_lt_comm₀ hp0 hw0).mp hw, hf.integrable_norm_rpow'⟩
  obtain ⟨u, hu, hi⟩ := hed
  obtain ⟨K, hK⟩ := absorb_log hq hu (d-1)
  apply HolderLogInput.input _ hm
  refine ⟨by simpa using ENNReal.ofReal_le_ofReal hq1, ?_⟩
  simp only [ENNReal.ofReal_ne_top, ↓reduceIte, ENNReal.toReal_ofReal hq.le]
  refine ((integrable_const (1 : ℝ)).add (hi.const_mul K)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    exact hK _ (norm_nonneg _)

/-- Increase each reciprocal by the same small positive number. This
also turns any infinite exponent into a finite one. -/
lemma lower_exponents {a : List (Slot X)} (hs : System μ a) (s : ℕ)
    (p : Fin a.length → ℝ≥0∞) (hp : ∑ i, (p i).toReal⁻¹ < 1)
    (hi : ∀ i, 1 ≤ p i ∧ MemLp (a.get i).f (p i) μ) :
    ∃ q : Fin a.length → ℝ≥0∞, (∑ i, (q i).toReal⁻¹ ≤ 1) ∧
      ∀ i, HolderInput μ (holderDim s i.val) (q i) (a.get i).f := by
  let r (i : Fin a.length) := (p i).toReal⁻¹
  let δ : ℝ := (1 - ∑ i, r i) / ((a.length : ℝ) + 1)
  have hd : 0 < δ := div_pos (sub_pos.mpr hp) (by positivity)
  let w (i : Fin a.length) := r i + δ
  have hw (i : Fin a.length) : 0 < w i := by unfold w r; positivity
  have hw1 : ∑ i, w i ≤ 1 := by
    have he : ((a.length : ℝ) + 1) * δ = 1 - ∑ i, r i :=
      mul_div_cancel₀ _ (by positivity)
    simp only [w, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith
  refine ⟨fun i => ENNReal.ofReal (w i)⁻¹, ?_, ?_⟩
  · have he (i : Fin a.length) : (ENNReal.ofReal (w i)⁻¹).toReal⁻¹ = w i := by
      rw [ENNReal.toReal_ofReal (inv_pos.mpr (hw i)).le, inv_inv]
    simp only [he]
    exact hw1
  · intro i
    refine lower_input (hi i).1 (hs.1 _ (a.get_mem i)).2 (hi i).2 _ (lt_add_of_pos_right _ hd) ?_
    exact (Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i)).trans hw1

end Holder

/-- With strict inequality in the reciprocal sum no logarithms are needed.
Even at p = ∞ essential boundedness suffices. -/
theorem holder_unbounded_strict (hfava : HolderFava μ)
    (J a : List (Slot X)) (hlim : LimitAt μ (J ++ a).length) (hb : HolderBounded μ J.length a.length)
    (hs : System μ (J ++ a)) (p : Fin (J ++ a).length → ℝ≥0∞)
    (hp : ∑ i, (p i).toReal⁻¹ < 1)
    (hi : ∀ i, 1 ≤ p i ∧ MemLp ((J ++ a).get i).f (p i) μ) :
    ∃ L, NormLimit μ 1 (J ++ a) L ∧ Result μ (dirs J) (J ++ a) L := by
  obtain ⟨q, hq, hq'⟩ := lower_exponents hs J.length p hp hi
  exact holder_unbounded hfava J a hlim hb hs q hq hq'

end Spatial
