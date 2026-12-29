-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.HolderCut

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

namespace Holder
variable {J a : List (Slot X)} {p : Fin a.length → ℝ≥0∞}

lemma dirs_mp (hs : System μ (J ++ a)) : ∀ T ∈ dirs J, MeasurePreserving T μ μ := by
  intro T h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  exact (hs.1 j (List.mem_append_left _ hj)).1

lemma slot_uniform [IsProbabilityMeasure μ] (hfava : HolderFava μ)
    {p : Fin (J ++ a).length → ℝ≥0∞} (hs : System μ (J ++ a))
    (hi : ∀ i, HolderInput μ (holderDim J.length i.val) (p i) ((J ++ a).get i).f)
    (i : Fin (J ++ a).length) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, 0 < t → ∀ᶠ B in atTop, ∀ ms : List ℕ,
      ms.length = (dirs J).length → ∀ N : ℕ,
      Q (dirs J) ms (avg ((J ++ a).get i).T N (tail B (power (J ++ a) p i))) x ≤ t := by
  have hm := (J ++ a).get_mem i
  have hT := (hs.1 _ hm).1
  have hc : ∀ T ∈ dirs J, Function.Commute ((J ++ a).get i).T T := by
    intro T h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact hs.2 _ hm j (List.mem_append_left _ hj)
  have hmem : i.val < (dirs J).length → (((J ++ a).get i).T : X → X) ∈ dirs J := by
    simp only [dirs, List.length_map]
    intro h
    apply List.mem_map.mpr
    refine ⟨J[i.val], List.getElem_mem h, ?_⟩
    rw [List.get_eq_getElem, List.getElem_append_left h]
  refine spatial_tail hfava (dirs_mp hs) hT hc hmem (power_meas hs p i)
    (power_nonneg _ _ i) ?_
  simpa only [dirs, List.length_map] using input_moment hi i

lemma majorant_uniform [IsProbabilityMeasure μ] (hfava : HolderFava μ)
    {p : Fin (J ++ a).length → ℝ≥0∞} (hs : System μ (J ++ a))
    (hi : ∀ i, HolderInput μ (holderDim J.length i.val) (p i) ((J ++ a).get i).f)
    {D : ℝ} (hd : 1 ≤ D) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, 0 < t → ∀ᶠ B in atTop, ∀ ms : List ℕ,
      ms.length = (dirs J).length → ∀ N : ℕ,
      Q (dirs J) ms (majorant (J ++ a) p D B N) x ≤ t := by
  filter_upwards [ae_all_iff.mpr (slot_uniform hfava hs hi)] with x hx t ht
  let k := (J ++ a).length
  let u := t / (D ^ k * ((k : ℝ) + 1))
  have hD : 0 < D := zero_lt_one.trans_le hd
  have hu : 0 < u := by unfold u; positivity
  filter_upwards [eventually_all.mpr (fun i => hx i u hu)] with B hB ms hm N
  unfold majorant
  rw [q_mul, q_sum]
  calc
    _ ≤ D ^ k * ∑ _i : Fin k, u := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hB i ms hm N)) (by positivity)
    _ = D ^ k * ((k : ℝ) * u) := by simp
    _ ≤ D ^ k * (((k : ℝ) + 1) * u) := by gcongr; linarith
    _ = t := by rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : D ^ k * ((k : ℝ) + 1) ≠ 0)]

/-- Pass a pointwise limit through all of the finitely many translates
of each fixed rectangle, then take the countable intersection over lengths. -/
lemma ae_q_tendsto {T : List (X → X)} (hT : ∀ S ∈ T, MeasurePreserving S μ μ)
    {f : ℕ → X → ℝ} {g : X → ℝ}
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ∀ᵐ x ∂μ, ∀ ms : List ℕ, Tendsto (fun n => Q T ms (f n) x) atTop (𝓝 (Q T ms g x)) := by
  rw [ae_all_iff]
  intro ms
  induction T generalizing ms with
  | nil => exact h
  | cons S T ih =>
    cases ms with
    | nil => exact h
    | cons M ms =>
      have hS := hT S List.mem_cons_self
      have hi := ih (fun R hr => hT R (List.mem_cons_of_mem _ hr)) ms
      filter_upwards [ae_all_iff.mpr (fun m : ℕ =>
        (hS.iterate (m+1)).quasiMeasurePreserving.ae hi)] with x hx
      simp only [Q, avg]
      exact (tendsto_finsetSum _ (fun m _ => hx m)).const_mul _

/-- Common subsequence for the untruncated and bounded norm limits. -/
lemma ae_limit_pair {b : List (Slot X)} {L l : X → ℂ}
    (hL : NormLimit μ 1 a L) (hl : NormLimit μ 2 b l) :
    ∃ u : ℕ → ℕ, ∀ᵐ x ∂μ, Tendsto (fun n => ‖A a (u n) x - A b (u n) x‖) atTop
        (𝓝 ‖L x - l x‖) := by
  have ha := tendstoInMeasure_of_tendsto_eLpNorm (f := A a) (g := L)
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) hL.2.2
  have hb := tendstoInMeasure_of_tendsto_eLpNorm (f := A b) (g := l)
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hl.2.2
  obtain ⟨u, hu, ha'⟩ := ha.exists_seq_tendsto_ae
  obtain ⟨v, hv, hb'⟩ := (hb.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨u ∘ v, ?_⟩
  filter_upwards [ha', hb'] with x hx hy
  exact (((hx.comp hv.tendsto_atTop).sub hy).norm)

lemma limit_transfer {T : List (X → X)} (hT : ∀ S ∈ T, MeasurePreserving S μ μ)
    {b : List (Slot X)} {L l : X → ℂ}
    (hL : NormLimit μ 1 a L) (hl : NormLimit μ 2 b l) :
    ∀ᵐ x ∂μ, ∀ (ms : List ℕ) (t : ℝ),
      (∀ N, Q T ms (fun y => ‖A a N y - A b N y‖) x ≤ t) →
      Q T ms (fun y => ‖L y - l y‖) x ≤ t := by
  obtain ⟨u, hu⟩ := ae_limit_pair hL hl
  filter_upwards [ae_q_tendsto hT (f := fun n y => ‖A a (u n) y - A b (u n) y‖)
    (g := fun y => ‖L y - l y‖) hu] with x hx ms t ht
  exact le_of_tendsto' (hx ms) fun n => ht (u n)

omit [MeasurableSpace X] in
/-- At each point the whole band can be compared with the single average
at its upper endpoint. This step precedes taking spatial averages. -/
lemma avg_le_endpoint {C : ℝ} {L U : ℕ} (hL : 0 < L) (hle : L ≤ U)
    (hU : (U : ℝ) ≤ C * L) (T : X → X) {g : X → ℝ} (hg : ∀ y, 0 ≤ g y) (x : X) :
    avg T L g x ≤ C * avg T U g x := by
  have hp := hL.trans_le hle
  have ha : 0 ≤ avg T U g x :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => hg _))
  rw [avg, ← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < (L : ℝ))]
  calc
    _ ≤ ∑ m ∈ Finset.range U, g (T^[m+1] x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ => hg _
    _ = U * avg T U g x := by rw [avg, mul_inv_cancel_left₀ (by positivity : (U : ℝ) ≠ 0)]
    _ ≤ C * L * avg T U g x := mul_le_mul_of_nonneg_right hU ha
    _ = _ := by ring

def endpoint (C : ℝ) (N : ℕ) : ℕ := max N ⌊C * N⌋₊

lemma band_cut (hs : ∑ i, (p i).toReal⁻¹ ≤ 1) (hp : ∀ i, 1 ≤ p i)
    {D : ℝ} (hd : 1 ≤ D) (hinf : ∀ i, p i = ∞ → ∀ y, ‖(a.get i).f y‖ ≤ D)
    {B : ℕ} (hB : D ≤ (B : ℝ)) {C : ℝ} (hC : 1 ≤ C) {N : ℕ} (hN : 0 < N)
    {L : ℕ} (hL : L ∈ band C N) (x : X) :
    ‖A a L x - A (trunc B a) L x‖ ≤ C * majorant a p D B (endpoint C N) x := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hd' : 0 ≤ D := zero_le_one.trans hd
  obtain ⟨hnl, hlu⟩ := Finset.mem_Icc.mp hL
  have hu : (endpoint C N : ℝ) ≤ C * L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnl) hc)
    rw [endpoint, Nat.cast_max]
    exact max_le (le_mul_of_one_le_left (by positivity) hC) (Nat.floor_le (by positivity))
  refine (A_cut hs hp hd hinf hB L x).trans ?_
  unfold majorant
  rw [mul_left_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    avg_le_endpoint (hN.trans_le hnl) hlu hu _ (tail_nonneg _ _) x

lemma error_nonneg (a : List (Slot X)) (L : X → ℂ) (C : ℝ) (N : ℕ) (x : X) :
    0 ≤ bandDeviation a L C N x := by
  have h : N ∈ band C N := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩
  exact (norm_nonneg _).trans (Finset.le_sup' (fun n => ‖A a n x - L x‖) h)

lemma error_cut (hs : ∑ i, (p i).toReal⁻¹ ≤ 1) (hp : ∀ i, 1 ≤ p i)
    {D : ℝ} (hd : 1 ≤ D) (hinf : ∀ i, p i = ∞ → ∀ y, ‖(a.get i).f y‖ ≤ D)
    {B : ℕ} (hB : D ≤ (B : ℝ)) {C : ℝ} (hC : 1 ≤ C) {N : ℕ} (hN : 0 < N)
    (L l : X → ℂ) (x : X) :
    bandDeviation a L C N x ≤ bandDeviation (trunc B a) l C N x +
      C * majorant a p D B (endpoint C N) x + ‖L x - l x‖ := by
  refine Finset.sup'_le ⟨N, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩ _ ?_
  intro n hn
  have he : ‖A (trunc B a) n x - l x‖ ≤ bandDeviation (trunc B a) l C N x :=
    Finset.le_sup' (fun k => ‖A (trunc B a) k x - l x‖) hn
  have hdif := band_cut hs hp hd hinf hB hC hN hn x
  calc
    _ ≤ ‖A a n x - l x‖ + ‖l x - L x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [norm_sub_rev (l x) (L x)]
      linarith [norm_sub_le_norm_sub_add_norm_sub (A a n x) (A (trunc B a) n x) (l x)]

/-- At a point where truncation errors vanish uniformly and all bounded
truncations converge jointly, the unbounded system converges jointly. -/
lemma joint_of_trunc {T : List (X → X)} {x : X} {L : X → ℂ} {l : ℕ → X → ℂ}
    {C : ℝ} (hC : 1 ≤ C) (hs : ∑ i, (p i).toReal⁻¹ ≤ 1) (hp : ∀ i, 1 ≤ p i)
    {D : ℝ} (hd : 1 ≤ D) (hinf : ∀ i, p i = ∞ → ∀ y, ‖(a.get i).f y‖ ≤ D)
    (hu : ∀ t : ℝ, 0 < t → ∀ᶠ B in atTop, ∀ ms : List ℕ, ms.length = T.length →
      ∀ N : ℕ, Q T ms (majorant a p D B N) x ≤ t)
    (hl : ∀ B (ms : List ℕ) (t : ℝ),
      (∀ N, Q T ms (fun y => ‖A a N y - A (trunc B a) N y‖) x ≤ t) →
      Q T ms (fun y => ‖L y - l B y‖) x ≤ t)
    (hb : ∀ B, Joint T.length fun N ms => Q T ms (bandDeviation (trunc B a) (l B) C N) x) :
    Joint T.length fun N ms => Q T ms (bandDeviation a L C N) x := by
  intro ε hε
  have hc : 0 < C := zero_lt_one.trans_le hC
  let t := ε / 2 / (C+1)
  have ht : 0 < t := by unfold t; positivity
  have he : C * t + t = ε / 2 := by
    rw [← add_one_mul, mul_div_cancel₀ _ (by positivity : C + 1 ≠ 0)]
  obtain ⟨B, hBu, hB⟩ := ((hu t ht).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D))).exists
  obtain ⟨R, hR⟩ := hb B (ε / 2) (by positivity)
  refine ⟨max 1 R, fun N hN ms hm => ?_⟩
  obtain ⟨hpos, hn⟩ := max_le_iff.mp hN
  have hm' : Sides T.length R ms := ⟨hm.1, fun m h => (max_le_iff.mp (hm.2 m h)).2⟩
  have herr := (le_abs_self _).trans_lt (hR N hn ms hm')
  have hlim := hl B ms t fun M =>
    (q_mono T ms x (A_cut hs hp hd hinf hB M)).trans (hBu ms hm.1 M)
  rw [abs_of_nonneg (q_nonneg T ms x (error_nonneg a L C N))]
  refine (q_mono T ms x (error_cut hs hp hd hinf hB hC hpos L (l B))).trans_lt ?_
  rw [q_add, q_add, q_mul]
  have hmaj := mul_le_mul_of_nonneg_left (hBu ms hm.1 (endpoint C N)) hc.le
  linarith
end Holder
end Spatial
