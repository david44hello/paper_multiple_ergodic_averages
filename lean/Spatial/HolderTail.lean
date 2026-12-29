-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.HolderFava
public import Spatial.HolderMerge

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Number of directions after merging the repeated average in a spatial slot. -/
def holderDim (s i : ℕ) : ℕ := if i < s then s else s + 1

namespace Holder

section
variable {Y : Type*} (J : List (Y → Y)) (ms : List ℕ) (x : Y)
  {f g : Y → ℝ}

lemma q_mono (h : ∀ y, f y ≤ g y) : Q J ms f x ≤ Q J ms g x := by
  induction J generalizing ms x with
  | nil => exact h _
  | cons T J ih =>
    cases ms with
    | nil => exact h _
    | cons M ms =>
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => ih _ _) (by positivity)

lemma q_nonneg (h : ∀ y, 0 ≤ f y) : 0 ≤ Q J ms f x := by
  induction J generalizing ms x with
  | nil => exact h _
  | cons T J ih =>
    cases ms with
    | nil => exact h _
    | cons M ms =>
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ih _ _)

lemma q_add (f g : Y → ℝ) : Q J ms (fun y => f y + g y) x = Q J ms f x + Q J ms g x := by
  induction J generalizing ms x with
  | nil => rfl
  | cons T J ih =>
    cases ms with
    | nil => rfl
    | cons M ms => simp only [Q, avg, ih, Finset.sum_add_distrib, mul_add]

lemma q_mul (c : ℝ) (f : Y → ℝ) : Q J ms (fun y => c * f y) x = c * Q J ms f x := by
  induction J generalizing ms x with
  | nil => rfl
  | cons T J ih =>
    cases ms with
    | nil => rfl
    | cons M ms =>
      simp only [Q, avg, ih, ← Finset.mul_sum]
      ring

lemma q_sum {ι : Type*} [Fintype ι] (f : ι → Y → ℝ) :
    Q J ms (fun y => ∑ i, f i y) x = ∑ i, Q J ms (f i) x := by
  induction J generalizing ms x with
  | nil => rfl
  | cons T J ih =>
    cases ms with
    | nil => rfl
    | cons M ms =>
      simp only [Q, avg, ih, ← Finset.mul_sum]
      rw [Finset.sum_comm]

lemma q_snoc (T : Y → Y) (N : ℕ) (hm : ms.length = J.length) (g : Y → ℝ) :
    Q (J ++ [T]) (ms ++ [N]) g x = Q J ms (avg T N g) x := by
  induction J generalizing ms x with
  | nil => cases ms <;> simp_all [Q]
  | cons S J ih =>
    cases ms with
    | nil => simp at hm
    | cons M ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hm
      simp only [List.cons_append, Q, avg, ih ms _ hm]
end

/-- The strict cutoff also works for unbounded nonnegative real inputs. -/
def tail (B : ℕ) (g : X → ℝ) (x : X) : ℝ := if (B : ℝ) < g x then g x else 0

variable {g : X → ℝ} {d : ℕ}

lemma tail_meas (h : Measurable g) (B : ℕ) : Measurable (tail B g) :=
  Measurable.ite (measurableSet_lt measurable_const h) h measurable_const

omit [MeasurableSpace X] in
lemma tail_nonneg (B : ℕ) (g : X → ℝ) (x : X) : 0 ≤ tail B g x := by
  unfold tail
  split <;> linarith [Nat.cast_nonneg (α := ℝ) B]

omit [MeasurableSpace X] in
lemma tail_anti {B C : ℕ} (h : B ≤ C) (g : X → ℝ) (x : X) :
    tail C g x ≤ tail B g x := by
  by_cases hc : (C : ℝ) < g x
  · simp [tail, hc, (Nat.cast_le.mpr h).trans_lt hc]
  · simp only [tail, ite_eq_right hc]
    exact tail_nonneg B g x

lemma tail_integrable (hg : Measurable g) (hi : Integrable g μ) (B : ℕ) :
    Integrable (tail B g) μ :=
  hi.indicator (measurableSet_lt (measurable_const (a := (B : ℝ))) hg)

lemma tail_vanish (hg : Measurable g) (hn : ∀ x, 0 ≤ g x) (hi : Integrable g μ) :
    Tendsto (fun B => ∫ x, tail B g x ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero X ℝ (μ := μ)]
  apply tendsto_integral_of_dominated_convergence g
    (fun B => (tail_meas hg B).aestronglyMeasurable) hi
  · intro B
    filter_upwards with x
    rw [Real.norm_of_nonneg (tail_nonneg _ _ _)]
    unfold tail
    split
    · exact le_rfl
    · exact hn x
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g x))] with B h
    simp [tail, not_lt.mpr h]

lemma le_moment (d : ℕ) {z : ℝ} (hz : 0 ≤ z) : z ≤ holderMoment d z := by
  apply le_mul_of_one_le_right hz
  exact one_le_pow₀ (le_add_of_nonneg_right (le_max_right _ _))

lemma meas_moment (d : ℕ) (hg : Measurable g) :
    Measurable (fun x => holderMoment d (g x)) := by
  unfold holderMoment
  fun_prop

lemma integrable_of_moment (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x => holderMoment d (g x)) μ) : Integrable g μ :=
  hi.mono' hg.aestronglyMeasurable (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (hn x)).le.trans (le_moment d (hn x)))

omit [MeasurableSpace X] in
lemma moment_tail (B : ℕ) (g : X → ℝ) (d : ℕ) (x : X) :
    holderMoment d (tail B g x) =
      if (B : ℝ) < g x then holderMoment d (g x) else 0 := by
  by_cases h : (B : ℝ) < g x <;> simp [tail, h, holderMoment]

lemma moment_tail_integrable (B : ℕ) (hg : Measurable g)
    (hi : Integrable (fun x => holderMoment d (g x)) μ) :
    Integrable (fun x => holderMoment d (tail B g x)) μ := by
  simp only [moment_tail]
  exact hi.indicator (measurableSet_lt (measurable_const (a := (B : ℝ))) hg)

lemma moment_tail_vanish (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x => holderMoment d (g x)) μ) :
    Tendsto (fun B => ∫ x, holderMoment d (tail B g x) ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero X ℝ (μ := μ)]
  apply tendsto_integral_of_dominated_convergence _
    (fun B => (moment_tail_integrable B hg hi).aestronglyMeasurable) hi
  · intro B
    filter_upwards with x
    have h := (hn x).trans (le_moment d (hn x))
    rw [moment_tail]
    split
    · exact (Real.norm_of_nonneg h).le
    · simpa using h
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g x))] with B h
    simp [moment_tail, not_lt.mpr h]

/-- The exceptional set for arbitrarily late cutoffs is contained in every
single-cutoff exceptional set, by positivity of Q. -/
lemma fixed_threshold (hfava : HolderFava μ)
    {J : List (X → X)} (hne : J ≠ []) (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x => holderMoment J.length (g x)) μ)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂μ, ∀ᶠ B in atTop, ∀ ms : List ℕ, ms.length = J.length →
      Q J ms (tail B g) x ≤ t := by
  obtain ⟨K, -, hK⟩ := hfava J hne hJ t ht
  have hv := ENNReal.tendsto_ofReal ((moment_tail_vanish hg hn hi).const_mul K)
  rw [mul_zero, ENNReal.ofReal_zero] at hv
  rw [ae_iff, ← nonpos_iff_eq_zero]
  refine ge_of_tendsto' hv fun B => le_trans (measure_mono ?_)
    (hK _ (tail_meas hg B) (tail_nonneg B g) (moment_tail_integrable B hg hi))
  intro x hx
  by_contra h
  apply hx
  filter_upwards [eventually_ge_atTop B] with C hC ms hm
  exact (q_mono J ms x (tail_anti hC g)).trans (le_of_not_gt fun hh => h ⟨ms, hm, hh⟩)

/-- A single conull set suffices for all positive thresholds. -/
lemma all_thresholds (hfava : HolderFava μ)
    {J : List (X → X)} (hne : J ≠ []) (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x => holderMoment J.length (g x)) μ) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, 0 < t → ∀ᶠ B in atTop, ∀ ms : List ℕ, ms.length = J.length →
      Q J ms (tail B g) x ≤ t := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ =>
    fixed_threshold hfava hne hJ hg hn hi (t := 1 / ((n : ℝ) + 1)) (by positivity))] with x hx t ht
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt ht
  filter_upwards [hx n] with B hB ms hm
  exact (hB ms hm).trans hn'.le

/-- The extra inner length costs a dimension only outside the spatial slots. -/
lemma spatial_tail (hfava : HolderFava μ)
    {J : List (X → X)} (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    {S : X → X} (hS : MeasurePreserving S μ μ) (hc : ∀ T ∈ J, Function.Commute S T)
    {i : ℕ} (hmem : i < J.length → S ∈ J)
    (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x => holderMoment (holderDim J.length i) (g x)) μ) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, 0 < t → ∀ᶠ B in atTop, ∀ ms : List ℕ, ms.length = J.length →
      ∀ N : ℕ, Q J ms (avg S N (tail B g)) x ≤ t := by
  by_cases hj : i < J.length
  · simp [holderDim, hj] at hi
    have hne : J ≠ [] := by rintro rfl; simp at hj
    filter_upwards [all_thresholds hfava hne hJ hg hn hi] with x hx t ht
    filter_upwards [hx (t / 2) (by positivity)] with B hB ms hm N
    obtain ⟨ns, hns, h⟩ := holder_merge (hmem hj) hc (tail_nonneg B g) x ms hm N
    exact h.trans (by linarith [hB ns hns])
  · have hJ' : ∀ T ∈ J ++ [S], MeasurePreserving T μ μ := by
      intro T hT
      rcases List.mem_append.mp hT with h | h
      · exact hJ _ h
      · obtain rfl := List.mem_singleton.mp h
        exact hS
    have hi' : Integrable (fun x => holderMoment (J ++ [S]).length (g x)) μ := by
      simpa [holderDim, hj] using hi
    filter_upwards [all_thresholds hfava (by simp) hJ' hg hn hi'] with x hx t ht
    filter_upwards [hx t ht] with B hB ms hm N
    rw [← q_snoc J ms x S N hm]
    exact hB _ (by simp [hm])
end Holder
end Spatial
