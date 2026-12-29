-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.Defs.Lift
public import Spatial.Means

/-!
# Transfer of the spatial Cauchy criterion along conditional measures

In §4.1 the representation on a cube is given at each single time. We
apply it to differences of finite averages. Bounding the weight before
transporting spatial averages avoids any invariance assumption on it.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Spatial

set_option autoImplicit false

universe u v

section
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {J : List (X → X)} {V : List (Y → Y)}
    {κ : X → Measure Y}

private theorem map_iterate_fibre {T : X → X} {U : Y → Y}
    (hT : MeasurePreserving T μ μ) (hU : Measurable U)
    (he : ∀ᵐ x ∂μ, Measure.map U (κ x) = κ (T x)) (i : ℕ) :
    ∀ᵐ x ∂μ, Measure.map U^[i] (κ x) = κ (T^[i] x) := by
  induction i with
  | zero => exact Eventually.of_forall fun _ => Measure.map_id
  | succ i ih =>
    filter_upwards [he, hT.quasiMeasurePreserving.ae ih] with x hx hi
    rw [Function.iterate_succ, ← Measure.map_map (hU.iterate i) hU, hx]
    exact hi

/-- Transport a bound by a fibre integral through a rectangle of matched
directions. The inequality at the root is only required almost everywhere. -/
theorem Fibres.Q_le_integral (hf : Fibres μ ν J V κ)
    (hV : ∀ U ∈ V, MeasurePreserving U ν ν)
    {f : X → ℝ} {g : Y → ℝ} {D B : ℝ}
    (hle : ∀ᵐ x ∂μ, f x ≤ D * ∫ y, g y ∂κ x)
    (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y) (hgB : ∀ y, g y ≤ B)
    {ms : List ℕ} (hs : Sides V.length 1 ms) :
    ∀ᵐ x ∂μ, Q J ms f x ≤ D * ∫ y, Q V ms g y ∂κ x := by
  obtain ⟨hp, _, he⟩ := hf
  induction he generalizing ms with
  | nil => exact hle
  | @cons T U J V h _ ih =>
    obtain ⟨hT, hU, heq⟩ := h
    cases ms with
    | nil => simp [Sides] at hs
    | cons M ms =>
      have hs' : Sides V.length 1 ms := (Means.uncons hs).2
      have hV' : ∀ W ∈ V, MeasurePreserving W ν ν :=
        fun W hW => hV W (List.mem_cons_of_mem U hW)
      have hq := Means.meas_Q hV' ms hg
      have htail := ih hV' hs'
      have hshift (i : ℕ) : ∀ᵐ x ∂μ,
          Q J ms f (T^[i+1] x) ≤ D * ∫ y, Q V ms g (U^[i+1] y) ∂κ x := by
        filter_upwards [((hT.iterate (i+1)).quasiMeasurePreserving.ae htail),
          map_iterate_fibre hT hU heq (i+1)] with x hx he
        rw [← integral_map (hU.iterate (i+1)).aemeasurable hq.aestronglyMeasurable, he]
        exact hx
      filter_upwards [ae_all_iff.mpr hshift] with x hx
      have := hp x
      have hint (i : ℕ) : Integrable (fun y => Q V ms g (U^[i+1] y)) (κ x) := by
        refine (integrable_const B).mono' (hq.comp (hU.iterate (i+1))).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Means.pos V ms hg₀ _)]
        exact Means.bound hs' hgB _
      simp only [Q, avg]
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint i), mul_left_comm D]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hx i

/-- The single-time identity extends by linearity to the averages. Take
the norm of their difference before any spatial translation. -/
private theorem norm_sub_A_le_integral
    {a : List (Slot X)} {b : List (Slot Y)} {K : Y → ℂ} {C D : ℝ}
    (hb : System ν b) (hC : 0 ≤ C) (hbC : ∀ i ∈ b, ∀ y, ‖i.f y‖ ≤ C)
    (hK : Measurable K) (hKD : ∀ y, ‖K y‖ ≤ D)
    {x : X} {ρ : Measure Y} [IsProbabilityMeasure ρ]
    (ht : ∀ i : ℕ, term a i x = ∫ y, K y * term b i y ∂ρ) (n m : ℕ) :
    ‖A a n x - A a m x‖ ≤ D * ∫ y, ‖A b n y - A b m y‖ ∂ρ := by
  have htint (i : ℕ) : Integrable (term b i) ρ :=
    (integrable_const (C ^ b.length)).mono' (Means.meas_term hb i).aestronglyMeasurable
      (Eventually.of_forall (Means.bound_term hC hbC i))
  have haint (i : ℕ) : Integrable (A b i) ρ :=
    (integrable_const (C ^ b.length)).mono' (Means.meas_A hb i).aestronglyMeasurable
      (Eventually.of_forall (Means.bound_A hC hbC i))
  have hKA (i : ℕ) : Integrable (fun y => K y * A b i y) ρ :=
    (haint i).bdd_mul hK.aestronglyMeasurable (Eventually.of_forall hKD)
  have heq (j : ℕ) : A a j x = ∫ y, K y * A b j y ∂ρ := by
    calc
      _ = (j : ℂ)⁻¹ * ∫ y, ∑ i ∈ Finset.range j, K y * term b (i+1) y ∂ρ := by
        rw [integral_finsetSum _ (fun i _ =>
          (htint (i+1)).bdd_mul hK.aestronglyMeasurable (Eventually.of_forall hKD))]
        simp only [A, ht]
      _ = _ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [A, ← Finset.mul_sum, mul_left_comm]
  rw [heq, heq, ← integral_sub (hKA n) (hKA m), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((haint n).sub (haint m)).norm.const_mul D)
    (Eventually.of_forall fun y => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hKD y) (norm_nonneg _)

/-- Transfer the spatial Cauchy criterion from a bounded measurable sequence
when each difference satisfies the same fibre estimate at the root. -/
theorem Fibres.spatialCauchy_of_le_integral (hf : Fibres μ ν J V κ)
    (hV : ∀ U ∈ V, MeasurePreserving U ν ν)
    {z : ℕ → X → ℂ} {w : ℕ → Y → ℂ} {B D : ℝ}
    (hw : ∀ n, Measurable (w n)) (hwB : ∀ n y, ‖w n y‖ ≤ B)
    (hle : ∀ n m, ∀ᵐ x ∂μ, ‖z n x - z m x‖ ≤ D * ∫ y, ‖w n y - w m y‖ ∂κ x)
    (hc : SpatialCauchy ν V w) : SpatialCauchy μ J z := by
  have hmeas (n m : ℕ) : Measurable (fun y => ‖w n y - w m y‖) :=
    ((hw n).sub (hw m)).norm
  have hbound (n m : ℕ) (y : Y) : ‖w n y - w m y‖ ≤ B + B :=
    (norm_sub_le _ _).trans (add_le_add (hwB n y) (hwB m y))
  -- Take a single exceptional set for every choice of the lengths.
  have hQ : ∀ᵐ x ∂μ, ∀ n m : ℕ, ∀ ms, Sides V.length 1 ms →
      Q J ms (fun t => ‖z n t - z m t‖) x ≤
        D * ∫ y, Q V ms (fun t => ‖w n t - w m t‖) y ∂κ x := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => ae_all_iff.mpr fun ms =>
      ae_all_iff.mpr fun hs => ?_
    exact hf.Q_le_integral hV (hle n m) (hmeas n m) (fun _ => norm_nonneg _) (hbound n m) hs
  unfold SpatialCauchy at hc ⊢
  filter_upwards [hQ, hf.null _ hc] with x hx hcₓ
  have := hf.prob x
  intro ε hε
  rw [hf.equiv.length_eq]
  -- At a bad root, choose a violating rectangle with all parameters at least k+1.
  by_contra! h
  choose n hn m hm ms hms hbad using fun k : ℕ => h (k+1)
  have hs (k : ℕ) : Sides V.length 1 (ms k) :=
    Means.shrink (hms k) (Nat.succ_pos k)
  let F (k : ℕ) := Q V (ms k) (fun t => ‖w (n k) t - w (m k) t‖)
  have hpos (k : ℕ) (y : Y) : 0 ≤ F k y :=
    Means.pos V (ms k) (fun _ => norm_nonneg _) y
  have hconv : ∀ᵐ y ∂κ x, Tendsto (fun k => F k y) atTop (𝓝 0) := by
    filter_upwards [hcₓ] with y hy
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    obtain ⟨R, hR⟩ := hy δ hδ
    filter_upwards [eventually_ge_atTop R] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos k y)]
    have hRk := hk.trans (Nat.le_succ k)
    exact hR _ (hRk.trans (hn k)) _ (hRk.trans (hm k)) _ (Means.shrink (hms k) hRk)
  have hdom (k : ℕ) : ∀ᵐ y ∂κ x, ‖F k y‖ ≤ B + B := by
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos k y)]
    exact Means.bound (hs k) (hbound (n k) (m k)) y
  have hint := tendsto_integral_of_dominated_convergence (μ := κ x)
    (F := F) (f := fun _ => 0) (fun _ => B + B)
    (fun k => (Means.meas_Q hV (ms k) (hmeas (n k) (m k))).aestronglyMeasurable)
    (integrable_const _) hdom hconv
  have hlim : Tendsto (fun k => D * ∫ y, F k y ∂κ x) atTop (𝓝 0) := by
    simpa using hint.const_mul D
  exact hε.not_ge (ge_of_tendsto' hlim fun k =>
    (hbad k).trans (hx (n k) (m k) (ms k) (hs k)))

end

/-- Cube transfer for the box-factor step of §4.1, in Cauchy form. -/
theorem spatialCauchy_transfer
    {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a : List (Slot X)} {b : List (Slot Y)}
    {J : List (X → X)} {V : List (Y → Y)} {κ : X → Measure Y} {K : Y → ℂ}
    (hb : System ν b) (hbd : Bdd b) (hf : Fibres μ ν J V κ)
    (hV : ∀ U ∈ V, MeasurePreserving U ν ν)
    (hK : Measurable K) (hKb : ∃ D : ℝ, ∀ y, ‖K y‖ ≤ D)
    (ht : ∀ᵐ x ∂μ, ∀ n : ℕ, term a n x = ∫ y, K y * term b n y ∂κ x)
    (hc : SpatialCauchy ν V (A b)) : SpatialCauchy μ J (A a) := by
  obtain ⟨c, hbc⟩ := hbd
  obtain ⟨D, hKD⟩ := hKb
  have hbC : ∀ i ∈ b, ∀ y, ‖i.f y‖ ≤ max 0 c :=
    fun i hi y => (hbc i hi y).trans (le_max_right _ _)
  refine hf.spatialCauchy_of_le_integral hV (Means.meas_A hb)
    (Means.bound_A (le_max_left 0 c) hbC) (D := D) ?_ hc
  intro n m
  filter_upwards [ht] with x hx
  have := hf.prob x
  exact norm_sub_A_le_integral hb (le_max_left 0 c) hbC hK hKD hx n m

end Spatial
