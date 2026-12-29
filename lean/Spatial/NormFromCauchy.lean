-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Spatial.Representative
public import Spatial.Means

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {J : List (X → X)}

namespace Means

private theorem integrable_integral_Q {ms : List ℕ} {f : X → ℝ}
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hm : Sides J.length 1 ms)
    (hf : Integrable f μ) :
    Integrable (Q J ms f) μ ∧ (∫ x, Q J ms f x ∂μ) = ∫ x, f x ∂μ := by
  induction J generalizing ms with
  | nil => exact ⟨hf, rfl⟩
  | cons T J ih =>
    cases ms with
    | nil => simp [Sides] at hm
    | cons M ms =>
      obtain ⟨hM, hms⟩ := uncons hm
      obtain ⟨hi, he⟩ := ih (fun U hU => hJ U (List.mem_cons_of_mem _ hU)) hms
      have ht := hJ T List.mem_cons_self
      have hcomp (n : ℕ) : Integrable (fun x => Q J ms f (T^[n] x)) μ :=
        (ht.iterate n).integrable_comp_of_integrable hi
      have heq (n : ℕ) : (∫ x, Q J ms f (T^[n] x) ∂μ) = ∫ x, f x ∂μ := by
        have hn := ht.iterate n
        rw [← integral_map hn.measurable.aemeasurable, hn.map_eq, he]
        rw [hn.map_eq]
        exact hi.aestronglyMeasurable
      simp only [Q, avg]
      constructor
      · exact (integrable_finsetSum _ fun i _ => hcomp (i+1)).const_mul _
      · rw [integral_const_mul, integral_finsetSum _ (fun i _ => hcomp (i+1))]
        simp only [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact inv_mul_cancel_left₀ (by positivity) _

/-- Positive spatial averages preserve the integral, even for noninvertible maps. -/
theorem integral_Q {ms : List ℕ} {f : X → ℝ}
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hm : Sides J.length 1 ms)
    (hf : Integrable f μ) : (∫ x, Q J ms f x ∂μ) = ∫ x, f x ∂μ :=
  (integrable_integral_Q hJ hm hf).2

end Means

/-- Use the product order on the two lengths. For each pair, take every spatial
side equal to one more than the first length. The integral is independent of
this choice, and all sides tend to infinity. -/
private theorem integral_norm_sub_tendsto [IsFiniteMeasure μ] {u : ℕ → X → ℂ} {B : ℝ}
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hu : ∀ n, MemLp (u n) 2 μ)
    (hb : ∀ n m x, ‖u n x - u m x‖ ≤ B) (hc : SpatialCauchy μ J u) :
    Tendsto (fun p : ℕ × ℕ => ∫ x, ‖u p.1 x - u p.2 x‖ ∂μ) atTop (𝓝 0) := by
  let d (p : ℕ × ℕ) (x : X) := ‖u p.1 x - u p.2 x‖
  let ms (p : ℕ × ℕ) := List.replicate J.length (p.1 + 1)
  have hms (p : ℕ × ℕ) : Sides J.length (p.1 + 1) (ms p) :=
    ⟨List.length_replicate, fun _ h => (List.eq_of_mem_replicate h).ge⟩
  have hpos (p : ℕ × ℕ) : Sides J.length 1 (ms p) :=
    Means.shrink (hms p) (Nat.succ_pos p.1)
  let F (p : ℕ × ℕ) := Q J (ms p) (d p)
  have hi (p : ℕ × ℕ) : Integrable (d p) μ :=
    (((hu p.1).sub (hu p.2)).integrable (by norm_num)).norm
  have hF (p : ℕ × ℕ) (x : X) : 0 ≤ F p x :=
    Means.pos J (ms p) (fun _ => norm_nonneg _) x
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun p => F p x) atTop (𝓝 0) := by
    filter_upwards [hc] with x hx
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨R, hR⟩ := hx ε hε
    filter_upwards [eventually_ge_atTop (R, R)] with p hp
    rw [dist_zero_right, Real.norm_of_nonneg (hF p x)]
    exact hR _ hp.1 _ hp.2 _ (Means.shrink (hms p) (hp.1.trans (Nat.le_succ _)))
  have ht : Tendsto (fun p => ∫ x, F p x ∂μ) atTop (𝓝 0) := by
    have hmeas (p : ℕ × ℕ) : AEStronglyMeasurable (F p) μ :=
      (Means.integrable_integral_Q hJ (hpos p) (hi p)).1.aestronglyMeasurable
    have hbound (p : ℕ × ℕ) (x : X) : ‖F p x‖ ≤ B := by
      rw [Real.norm_of_nonneg (hF p x)]
      exact Means.bound (hpos p) (hb p.1 p.2) x
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := F) (f := fun _ => 0) (fun _ => B) (Eventually.of_forall hmeas)
      (Eventually.of_forall fun p => Eventually.of_forall (hbound p)) (integrable_const B) hlim
  exact ht.congr' (Eventually.of_forall fun p => Means.integral_Q hJ (hpos p) (hi p))

private theorem dist_toLp_two {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) = Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) := by
  rw [dist_eq_norm, ← MemLp.toLp_sub hf hg, Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hf.sub hg).aestronglyMeasurable]
  simp [Real.sqrt_eq_rpow, one_div]

/-- Under the uniform difference bound, the squared L² distance is at most
the bound times the L¹ distance. -/
private theorem cauchySeq_toLp_two [IsFiniteMeasure μ] {u : ℕ → X → ℂ} {B : ℝ}
    (hu : ∀ n, MemLp (u n) 2 μ) (hb : ∀ n m x, ‖u n x - u m x‖ ≤ B)
    (h : Tendsto (fun p : ℕ × ℕ => ∫ x, ‖u p.1 x - u p.2 x‖ ∂μ) atTop (𝓝 0)) :
    CauchySeq (fun n => (hu n).toLp (u n)) := by
  have hsq : Tendsto (fun p : ℕ × ℕ => ∫ x, ‖u p.1 x - u p.2 x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hupper := h.const_mul B
    rw [mul_zero] at hupper
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun p => ?_) hupper
    have hd := (hu p.1).sub (hu p.2)
    rw [← integral_const_mul]
    refine integral_mono hd.norm.integrable_sq ((hd.integrable (by norm_num)).norm.const_mul B)
      (fun x => ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hb _ _ x) (norm_nonneg _)
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  simpa only [dist_toLp_two, Real.sqrt_zero] using hsq.sqrt

/-- The spatial Cauchy criterion supplies the norm limit for bounded inputs. -/
theorem normLimit_of_spatialCauchy {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {J : List (X → X)} {a : List (Slot X)}
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hs : System μ a) (hb : Bdd a)
    (hc : SpatialCauchy μ J (A a)) : ∃ L, NormLimit μ 2 a L := by
  obtain ⟨D, hD⟩ := hb
  let B := (max 0 D) ^ a.length
  have hA (n : ℕ) (x : X) : ‖A a n x‖ ≤ B :=
    Means.bound_A (le_max_left 0 D) (fun i hi y => (hD i hi y).trans (le_max_right 0 D)) n x
  have hu (n : ℕ) : MemLp (A a n) 2 μ :=
    MemLp.of_bound (Means.meas_A hs n).aestronglyMeasurable B (Eventually.of_forall (hA n))
  have hd (n m : ℕ) (x : X) : ‖A a n x - A a m x‖ ≤ B + B :=
    (norm_sub_le _ _).trans (add_le_add (hA n x) (hA m x))
  have h₁ := integral_norm_sub_tendsto hJ hu hd hc
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_toLp_two hu hd h₁)
  obtain ⟨L, hm, he, hL⟩ := norm_representative v
  refine ⟨L, hm, hL, ?_⟩
  have heq : hL.toLp L = v := Lp.ext (hL.coeFn_toLp.trans he.symm)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (A a) hu L hL).mp
  rwa [heq]

end Spatial
