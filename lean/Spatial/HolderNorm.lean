-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.HolderCut
public import Spatial.HolderL1

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

namespace Holder
variable {a : List (Slot X)} {p : Fin a.length → ℝ≥0∞} {s : ℕ}

lemma avg_integrable {T : X → X} (hT : MeasurePreserving T μ μ)
    {g : X → ℝ} (hg : Integrable g μ) (N : ℕ) :
    Integrable (avg T N g) μ := by
  unfold avg
  apply Integrable.const_mul
  exact integrable_finsetSum _ fun n _ =>
    ((hT.iterate (n+1)).integrable_comp hg.aestronglyMeasurable).mpr hg

lemma avg_integral {T : X → X} (hT : MeasurePreserving T μ μ)
    {g : X → ℝ} (hg : Integrable g μ) {N : ℕ} (hN : 0 < N) :
    ∫ x, avg T N g x ∂μ = ∫ x, g x ∂μ := by
  have hi (n : ℕ) : Integrable (fun x => g (T^[n] x)) μ :=
    ((hT.iterate n).integrable_comp hg.aestronglyMeasurable).mpr hg
  have he (n : ℕ) : ∫ x, g (T^[n] x) ∂μ = ∫ x, g x ∂μ := by
    have h := hT.iterate n
    rw [← integral_map h.measurable.aemeasurable, h.map_eq]
    rw [h.map_eq]
    exact hg.aestronglyMeasurable
  unfold avg
  rw [integral_const_mul, integral_finsetSum _ (fun n _ => hi (n+1))]
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

lemma majorant_norm (hs : System μ a) (hp : ∀ i, Integrable (power a p i) μ)
    {D : ℝ} (hd : 1 ≤ D) (B : ℕ) {N : ℕ} (hN : 0 < N) :
    eLpNorm (majorant a p D B N) 1 μ =
      ENNReal.ofReal (D ^ a.length * ∑ i, ∫ x, tail B (power a p i) x ∂μ) := by
  have ht (i : Fin a.length) := tail_integrable (power_meas hs p i) (hp i) B
  have hT (i : Fin a.length) := (hs.1 (a.get i) (a.get_mem i)).1
  have havg (i : Fin a.length) := avg_integrable (hT i) (ht i) N
  have hint : Integrable (majorant a p D B N) μ :=
    (integrable_finsetSum Finset.univ (fun i _ => havg i)).const_mul _
  have hn (x : X) : 0 ≤ majorant a p D B N x := by
    have hD : 0 ≤ D := zero_le_one.trans hd
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => tail_nonneg _ _ _))
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint]
  simp only [Real.norm_of_nonneg (hn _)]
  unfold majorant
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => havg i)]
  simp only [avg_integral (hT _) (ht _) hN]

variable [IsProbabilityMeasure μ]

/-- Uniform L¹ approximation of every positive length by the very same
truncation. No rate of norm convergence for the bounded system is needed. -/
lemma uniform_l1 (hs : System μ a) (hp : ∑ i, (p i).toReal⁻¹ ≤ 1)
    (hi : ∀ i, HolderInput μ (holderDim s i.val) (p i) (a.get i).f)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ B in atTop, ∀ N : ℕ, 0 < N →
      eLpNorm (A a N - A (trunc B a) N) 1 μ ≤ ε := by
  obtain ⟨D, hd, hinf⟩ := infinity_bound hi
  have hint (i : Fin a.length) := integrable_of_moment (power_meas hs p i)
    (power_nonneg a p i) (input_moment hi i)
  have ht (i : Fin a.length) := tail_vanish (power_meas hs p i) (power_nonneg a p i) (hint i)
  have hv := ENNReal.tendsto_ofReal
    ((tendsto_finsetSum Finset.univ (fun i _ => ht i)).const_mul (D ^ a.length))
  simp only [Finset.sum_const_zero, mul_zero, ENNReal.ofReal_zero] at hv
  filter_upwards [hv.eventually (gt_mem_nhds hε),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D)] with B hεB hB N hN
  have hm := ((meas_A hs N).sub (meas_A (system_trunc hs B) N)).aestronglyMeasurable (μ := μ)
  refine (eLpNorm_mono_real hm (A_cut hp (fun i => (hi i).1) hd hinf hB N)).trans ?_
  rw [majorant_norm hs hint hd B hN]
  exact le_of_lt hεB

lemma norm_limit (hlim : LimitAt μ a.length) (hs : System μ a)
    (hp : ∑ i, (p i).toReal⁻¹ ≤ 1)
    (hi : ∀ i, HolderInput μ (holderDim s i.val) (p i) (a.get i).f) :
    ∃ L, NormLimit μ 1 a L := by
  apply holder_l1 (meas_A hs)
  intro ε hε
  have hh := ENNReal.half_pos hε.ne'
  obtain ⟨B, hB⟩ := (uniform_l1 hs hp hi hh).exists
  obtain ⟨l, -, hl, hv⟩ := hlim _ (by simp [trunc]) (system_trunc hs B) (bdd_trunc B a)
  refine ⟨l, hl.mono_exponent (by norm_num), ?_⟩
  filter_upwards [hv.eventually (gt_mem_nhds hh), eventually_gt_atTop 0] with n hn hn'
  change eLpNorm (A a n - l) 1 μ ≤ ε
  rw [← sub_add_sub_cancel (A a n) (A (trunc B a) n) l]
  refine (eLpNorm_add_le le_rfl).trans ?_
  exact (add_le_add (hB n hn') ((eLpNorm_le_eLpNorm_of_exponent_le
    (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans (le_of_lt hn))).trans (ENNReal.add_halves ε).le

end Holder
end Spatial
