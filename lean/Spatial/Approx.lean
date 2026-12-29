-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.Defs.Assertions
public import Spatial.Means
public import Spatial.Tail

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial
variable {X : Type*} {J : List (X → X)} {S : X → X} {D : ℝ} {u : ℕ → X → ℂ}

/-- Adding a last spatial direction puts its average innermost. -/
theorem Q_append_avg {ms : List ℕ} (h : ms.length = J.length)
    (S : X → X) (n : ℕ) (g : X → ℝ) :
    Q (J ++ [S]) (ms ++ [n]) g = Q J ms (avg S n g) := by
  induction J generalizing ms with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero h
    rfl
  | cons T J ih =>
    cases ms with
    | nil => exact absurd h (Nat.zero_ne_add_one _)
    | cons m ms =>
      simp only [List.cons_append, Q, ih (Nat.succ.inj h)]

variable [MeasurableSpace X] {μ : Measure X}

/-- For nonnegative errors with integrals tending to zero, all rectangular
limits exist on one set of full measure. Along a fixed subsequence these
limits tend to zero there. Each error may have a different bound. -/
theorem ae_Q_limit_subseq [IsFiniteMeasure μ] (hB : ScalarBirkhoff μ)
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) {g : ℕ → X → ℝ}
    (hm : ∀ k, Measurable (g k)) (hnn : ∀ k x, 0 ≤ g k x)
    (hb : ∀ k, ∃ B : ℝ, ∀ x, g k x ≤ B)
    (hint : Tendsto (fun k => ∫ x, g k x ∂μ) atTop (𝓝 0)) :
    ∃ (L : ℕ → X → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ k, Measurable (L k) ∧ Integrable (L k) μ ∧
        (∫ x, L k x ∂μ) = (∫ x, g k x ∂μ)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => L (φ k) x) atTop (𝓝 0) ∧
        ∀ k, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ ms, Sides J.length R ms →
          |Q J ms (g k) x - L k x| < ε := by
  choose B hBnd using hb
  have habs (k : ℕ) (x : X) : |g k x| ≤ B k := by
    rw [abs_of_nonneg (hnn k x)]
    exact hBnd k x
  choose L hLm hLb hLi hLc using fun k => ae_Q_limit hB hJ (hm k) (habs k)
  have hLint (k : ℕ) : Integrable (L k) μ :=
    (integrable_const (B k)).mono' (hLm k).aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hLb k x))
  have hLnn (k : ℕ) : ∀ᵐ x ∂μ, 0 ≤ L k x := by
    filter_upwards [hLc k] with x hx
    by_contra! hneg
    obtain ⟨R, hR⟩ := hx (-L k x) (neg_pos.mpr hneg)
    have hs : Sides J.length R (List.replicate J.length R) :=
      ⟨List.length_replicate, fun _ hm' => (List.eq_of_mem_replicate hm').ge⟩
    have hlt := lt_of_abs_lt (hR _ hs)
    linarith [Means.pos J (List.replicate J.length R) (hnn k) x]
  have hnorm (k : ℕ) : eLpNorm (L k) 1 μ = ENNReal.ofReal (∫ x, g k x ∂μ) := by
    have heq : (∫ x, ‖L k x‖ ∂μ) = (∫ x, L k x ∂μ) := by
      apply integral_congr_ae
      filter_upwards [hLnn k] with x hx
      exact (Real.norm_eq_abs _).trans (abs_of_nonneg hx)
    rw [eLpNorm_one_eq_lintegral_eNorm (hLm k).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hLint k), heq, hLi]
  have ht : TendstoInMeasure μ L atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    simpa only [sub_zero, hnorm, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hint
  obtain ⟨φ, hφ, hφt⟩ := ht.exists_seq_tendsto_ae
  refine ⟨L, φ, hφ, fun k => ⟨hLm k, hLint k, hLi k⟩, ?_⟩
  filter_upwards [hφt, ae_all_iff.mpr hLc] with x hx hx'
  exact ⟨hx, hx'⟩

omit [MeasurableSpace X] in
private theorem Q_norm_sub_le_approx {v : ℕ → X → ℂ} {g : X → ℝ}
    (he : ∀ n x, ‖u n x - v n x‖ ≤ D * avg S n g x)
    (J : List (X → X)) (ms : List ℕ) (n m : ℕ) (x : X) :
    Q J ms (fun y => ‖u n y - u m y‖) x ≤
      D * Q J ms (avg S n g) x + Q J ms (fun y => ‖v n y - v m y‖) x +
        D * Q J ms (avg S m g) x := by
  rw [← Means.mul, ← Means.mul, ← Means.add, ← Means.add]
  apply Means.mono
  intro y
  have ht := dist_triangle4 (u n y) (v n y) (v m y) (u m y)
  rw [dist_comm (v m y) (u m y)] at ht
  simp only [dist_eq_norm] at ht
  exact ht.trans (add_le_add (add_le_add (he n y) le_rfl) (he m y))

/-- Sequential approximation with no uniform bound on the approximants.
The direction controlling the error can be repeated in the spatial list. -/
theorem spatialCauchy_of_approx_seq [IsFiniteMeasure μ] (hB : ScalarBirkhoff μ)
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hD : 0 ≤ D) {v : ℕ → ℕ → X → ℂ} {g : ℕ → X → ℝ}
    (hm : ∀ k, Measurable (g k)) (hnn : ∀ k x, 0 ≤ g k x)
    (hb : ∀ k, ∃ B : ℝ, ∀ x, g k x ≤ B)
    (hint : Tendsto (fun k => ∫ x, g k x ∂μ) atTop (𝓝 0))
    (hv : ∀ k, SpatialCauchy μ J (v k))
    (he : ∀ k n x, ‖u n x - v k n x‖ ≤ D * avg S n (g k) x) :
    SpatialCauchy μ J u := by
  have hJS : ∀ T ∈ J ++ [S], MeasurePreserving T μ μ := by
    intro T hT
    rcases List.mem_append.mp hT with hT | hT
    · exact hJ T hT
    · rwa [List.mem_singleton.mp hT]
  obtain ⟨L, φ, _, _, hL⟩ := ae_Q_limit_subseq hB hJS hm hnn hb hint
  unfold SpatialCauchy at hv ⊢
  filter_upwards [hL, ae_all_iff.mpr hv] with x hx hvx
  intro ε hε
  let δ := ε / 4 / (D + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k, hk⟩ := (hx.1.eventually (gt_mem_nhds (half_pos hδ))).exists
  obtain ⟨r, hr⟩ := hx.2 (φ k) _ (half_pos hδ)
  obtain ⟨s, hs⟩ := hvx (φ k) _ (half_pos hε)
  refine ⟨max r s, fun n hn m hm' ms hms => ?_⟩
  -- Both errors use the same rectangular threshold, independently of n and m.
  have hq (a : ℕ) (ha : max r s ≤ a) :
      D * Q J ms (avg S a (g (φ k))) x ≤ ε / 4 := by
    have ht : Sides (J ++ [S]).length r (ms ++ [a]) := by
      refine ⟨by simp [hms.1], fun t ht => (le_max_left r s).trans ?_⟩
      rcases List.mem_append.mp ht with ht | ht
      · exact hms.2 t ht
      · rwa [List.mem_singleton.mp ht]
    have hlt := lt_of_abs_lt (hr _ ht)
    rw [Q_append_avg hms.1] at hlt
    have hu : Q J ms (avg S a (g (φ k))) x ≤ δ := by linarith only [hlt, hk]
    calc
      _ ≤ D * δ := mul_le_mul_of_nonneg_left hu hD
      _ ≤ (D + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε / 4 := mul_div_cancel₀ _ (by positivity)
  have hv' := hs n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm')
    ms (Means.shrink hms (le_max_right _ _))
  refine (Q_norm_sub_le_approx (he (φ k)) J ms n m x).trans_lt ?_
  linarith only [hq n hn, hv', hq m hm']

variable [IsProbabilityMeasure μ]

/-- The spatial Cauchy criterion is closed under approximation by errors
controlled by a single ergodic average with arbitrarily small integral. -/
theorem spatialCauchy_of_approx (hB : ScalarBirkhoff μ)
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hD : 0 ≤ D)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (v : ℕ → X → ℂ) (g : X → ℝ),
      Measurable g ∧ (∀ x, 0 ≤ g x) ∧ (∃ B : ℝ, ∀ x, g x ≤ B) ∧
      (∫ x, g x ∂μ) < ε ∧ SpatialCauchy μ J v ∧
      ∀ n x, ‖u n x - v n x‖ ≤ D * avg S n g x) :
    SpatialCauchy μ J u := by
  choose v g hm hnn hb hi hv he using fun k : ℕ => happrox (1 / (k + 1 : ℝ)) (by positivity)
  have hint : Tendsto (fun k => ∫ x, g k x ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k => integral_nonneg (hnn k))
      (fun k => (hi k).le)
  exact spatialCauchy_of_approx_seq hB hJ hS hD hm hnn hb hint hv he

variable {i : Slot X} {others : List (Slot X)}

/-- Replacing the first function leaves a single ergodic average of its
absolute error, multiplied by a bound depending only on the other slots. -/
theorem norm_A_sub_cons_le_avg (i : Slot X) (f : X → ℂ) (hD : 0 ≤ D)
    (hb : ∀ j ∈ others, ∀ y, ‖j.f y‖ ≤ D) (n : ℕ) (x : X) :
    ‖A (i :: others) n x - A ({ i with f := f } :: others) n x‖ ≤
      D ^ others.length * avg i.T n (fun y => ‖i.f y - f y‖) x := by
  rw [A, A, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast,
    avg, mul_left_comm (D ^ others.length), Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)) (by positivity)
  intro k _
  change ‖i.f (i.T^[k+1] x) * term others (k+1) x -
    f (i.T^[k+1] x) * term others (k+1) x‖ ≤ _
  rw [← sub_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (Means.bound_term hD hb _ _) (norm_nonneg _)

/-- Only the other slots and each individual absolute error need bounds. -/
theorem spatialCauchy_cons_of_approx_error (hB : ScalarBirkhoff μ)
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hT : MeasurePreserving i.T μ μ)
    (hb : Bdd others)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ f : X → ℂ,
      Measurable (fun x => ‖i.f x - f x‖) ∧ (∃ B : ℝ, ∀ x, ‖i.f x - f x‖ ≤ B) ∧
      (∫ x, ‖i.f x - f x‖ ∂μ) < ε ∧
      SpatialCauchy μ J (A ({ i with f := f } :: others))) :
    SpatialCauchy μ J (A (i :: others)) := by
  obtain ⟨B, hBnd⟩ := hb
  have hD : 0 ≤ max 0 B := le_max_left _ _
  have hothers : ∀ j ∈ others, ∀ y, ‖j.f y‖ ≤ max 0 B :=
    fun j hj y => (hBnd j hj y).trans (le_max_right _ _)
  apply spatialCauchy_of_approx hB hJ hT (pow_nonneg hD others.length)
  intro ε hε
  obtain ⟨f, hm, hbound, hi, hv⟩ := happrox ε hε
  exact ⟨A ({ i with f := f } :: others), fun x => ‖i.f x - f x‖, hm,
    fun _ => norm_nonneg _, hbound, hi, hv, norm_A_sub_cons_le_avg i f hD hothers⟩

/-- For bounded inputs, it suffices to approximate the first slot in L¹ by
bounded measurable functions for which the spatial Cauchy criterion holds. -/
theorem spatialCauchy_cons_of_approx (hB : ScalarBirkhoff μ)
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hT : MeasurePreserving i.T μ μ)
    (hi : Measurable i.f) (hb : Bdd (i :: others))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ f : X → ℂ,
      Measurable f ∧ (∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) ∧
      (∫ x, ‖i.f x - f x‖ ∂μ) < ε ∧
      SpatialCauchy μ J (A ({ i with f := f } :: others))) :
    SpatialCauchy μ J (A (i :: others)) := by
  obtain ⟨B, hBnd⟩ := hb
  have hothers : Bdd others := ⟨B, fun j hj => hBnd j (List.mem_cons_of_mem i hj)⟩
  apply spatialCauchy_cons_of_approx_error hB hJ hT hothers
  intro ε hε
  obtain ⟨f, hf, ⟨C, hC⟩, he, hv⟩ := happrox ε hε
  refine ⟨f, (hi.sub hf).norm, ⟨B + C, fun x => ?_⟩, he, hv⟩
  exact (norm_sub_le _ _).trans (add_le_add (hBnd i List.mem_cons_self x) (hC x))

/-- The norm formulation includes both L¹ approximation and the L²
density statement used for the box factor on a probability space. -/
theorem spatialCauchy_cons_of_approx_eLpNorm (hB : ScalarBirkhoff μ)
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (hT : MeasurePreserving i.T μ μ)
    (hi : Measurable i.f) (hb : Bdd (i :: others)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ f : X → ℂ,
      Measurable f ∧ (∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) ∧
      eLpNorm (fun x => i.f x - f x) p μ < ENNReal.ofReal ε ∧
      SpatialCauchy μ J (A ({ i with f := f } :: others))) :
    SpatialCauchy μ J (A (i :: others)) := by
  apply spatialCauchy_cons_of_approx hB hJ hT hi hb
  intro ε hε
  obtain ⟨f, hf, hbound, he, hv⟩ := happrox ε hε
  refine ⟨f, hf, hbound, (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_, hv⟩
  have hm : AEStronglyMeasurable (fun x => i.f x - f x) μ := (hi.sub hf).aestronglyMeasurable
  rw [integral_norm_eq_lintegral_eNorm hm, ← eLpNorm_one_eq_lintegral_eNorm hm]
  exact ENNReal.ofReal_toReal_le.trans_lt ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans_lt he)

end Spatial
