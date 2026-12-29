-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core

/-!
# Passing from individual lengths to a finite band

The endpoint bound for Cesàro means lets us approximate the whole band by a
bounded number of lengths. A mesh of step `N / q + 1` (natural division) has
rounding error at most `N / q`. Its size is bounded independently of `N`.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Spatial

set_option autoImplicit false

section Cesaro

variable {E : Type*} [NormedAddCommGroup E] {u : ℕ → E} {D : ℝ}

private lemma mesh_sum_le (hu : ∀ k, ‖u k‖ ≤ D) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, u k‖ ≤ (n : ℝ) * D := by
  calc
    _ ≤ ∑ _k ∈ Finset.range n, D := norm_sum_le_of_le _ fun k _ => hu k
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

variable [NormedSpace ℝ E]

private lemma mesh_mean_le (hu : ∀ k, ‖u k‖ ≤ D) (n : ℕ) :
    ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, u k)‖ ≤ D := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using (norm_nonneg _).trans (hu 0)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hn'.le), inv_mul_le_iff₀ hn']
  exact mesh_sum_le hu n

private lemma mesh_endpoint_of_le (hu : ∀ k, ‖u k‖ ≤ D) {m n : ℕ} (hmn : m ≤ n) :
    ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, u k) -
      (m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, u k)‖ ≤
      2 * D * ((n : ℝ) - m) / n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have : m = 0 := Nat.eq_zero_of_le_zero hmn
    simp [this]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdiff : 0 ≤ (n : ℝ) - m := sub_nonneg.mpr (by exact_mod_cast hmn)
  let b := (m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, u k)
  have hb : (m : ℝ) • b = ∑ k ∈ Finset.range m, u k := by
    rcases m.eq_zero_or_pos with hm | hm
    · simp [b, hm]
    exact smul_inv_smul₀ (by positivity : (m : ℝ) ≠ 0) _
  have htail := Finset.sum_range_add_sub_sum_range u m (n - m)
  rw [Nat.add_sub_of_le hmn] at htail
  have ht : ‖∑ k ∈ Finset.range (n - m), u (m + k)‖ ≤ ((n : ℝ) - m) * D := by
    rw [← Nat.cast_sub hmn]
    exact mesh_sum_le (u := fun k => u (m + k)) (fun k => hu _) _
  -- At scale n, the change is the sum over the new indices minus
  -- the same number of copies of the old mean.
  rw [le_div_iff₀' hn', ← norm_smul_of_nonneg hn'.le, smul_sub, smul_inv_smul₀ hn'.ne']
  calc
    _ = ‖(∑ k ∈ Finset.range (n - m), u (m + k)) - ((n : ℝ) - m) • b‖ := by
      rw [← htail, sub_smul, hb, sub_sub_sub_cancel_right]
    _ ≤ _ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul_of_nonneg hdiff]
      exact (add_le_add ht (mul_le_mul_of_nonneg_left (mesh_mean_le hu m) hdiff)).trans_eq
        (by ring)

/-- Endpoint estimate for bounded Cesàro means. It also holds when an
endpoint is zero, using the convention that the empty mean is zero. -/
theorem cesaro_endpoint_le (hu : ∀ k, ‖u k‖ ≤ D) (m n : ℕ) :
    ‖(m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, u k) -
      (n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, u k)‖ ≤
      2 * D * |(m : ℝ) - n| / (max m n : ℕ) := by
  rcases le_total m n with h | h
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),
      max_eq_right h]
    exact mesh_endpoint_of_le hu h
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), max_eq_left h]
    exact mesh_endpoint_of_le hu h

/-- Translating the averaging interval by `h` costs at most two boundary
pieces of length `h`, even when the intervals are disjoint. -/
theorem cesaro_shift_le (hu : ∀ k, ‖u k‖ ≤ D) (n h : ℕ) :
    ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, u (k + h)) -
      (n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, u k)‖ ≤ 2 * D * h / n := by
  have hdiff : (∑ k ∈ Finset.range n, u (k + h)) - (∑ k ∈ Finset.range n, u k) =
      (∑ k ∈ Finset.range h, u (n + k)) - (∑ k ∈ Finset.range h, u k) := by
    simp_rw [Nat.add_comm _ h]
    rw [← Finset.sum_range_add_sub_sum_range, ← Finset.sum_range_add_sub_sum_range,
      Nat.add_comm h n, sub_right_comm]
  rw [← smul_sub, hdiff, norm_smul_of_nonneg (by positivity), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by positivity)
  exact (add_le_add (mesh_sum_le (u := fun k => u (n + k)) (fun k => hu _) h)
    (mesh_sum_le hu h)).trans_eq (by ring)

end Cesaro

variable {X : Type*}

/-- Boundary cost of moving a spatial average by `h` iterates. -/
theorem avg_mesh_shift_le {g : X → ℝ} {D : ℝ} (hg : ∀ y, |g y| ≤ D)
    (T : X → X) (M h : ℕ) (x : X) :
    |avg T M g (T^[h] x) - avg T M g x| ≤ 2 * D * h / M := by
  have he (k : ℕ) : T^[k + h + 1] x = T^[k + 1] (T^[h] x) := by
    rw [Nat.add_right_comm, Function.iterate_add_apply T (k + 1) h]
  simpa only [avg, he, Real.norm_eq_abs, smul_eq_mul] using
    cesaro_shift_le (u := fun k => g (T^[k+1] x)) (D := D)
      (fun k => by rw [Real.norm_eq_abs]; exact hg _) M h

/-- Inserting a positive length `H` average in an existing direction of
length `M` costs at most `2 * D * H / M` for inputs bounded by `D`. -/
theorem avg_mesh_insert_le {g : X → ℝ} {D : ℝ} (hg : ∀ y, |g y| ≤ D)
    (T : X → X) (M : ℕ) {H : ℕ} (hH : 0 < H) (x : X) :
    |avg T M (avg T H g) x - avg T M g x| ≤ 2 * D * H / M := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hg x)
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have he : avg T M (avg T H g) x - avg T M g x =
      (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, (avg T M g (T^[h+1] x) - avg T M g x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hH'.ne']
    simp only [avg, ← Finset.mul_sum, ← Function.iterate_add_apply]
    rw [Finset.sum_comm, mul_left_comm]
    congr 3
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.add_comm (h + 1) (m + 1)]
  rw [he, abs_mul, abs_of_nonneg (inv_nonneg.mpr hH'.le), inv_mul_le_iff₀ hH']
  calc
    _ ≤ ∑ _h ∈ Finset.range H, 2 * D * H / M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h hh => ?_)
      have hh' : h + 1 ≤ H := Finset.mem_range.mp hh
      refine (avg_mesh_shift_le hg T M (h + 1) x).trans ?_
      gcongr
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

-- Positivity and linearity of the spatial averages let us keep a single
-- additive error, independently of the number of directions.
private lemma mesh_Q_bound {c : ℝ} (hc : 0 ≤ c) {K : ℕ} {f : X → ℝ} {g : ℕ → X → ℝ}
    (hf : ∀ y, |f y| ≤ c + ∑ i ∈ Finset.range K, g i y)
    (J : List (X → X)) (ms : List ℕ) (x : X) :
    |Q J ms f x| ≤ c + ∑ i ∈ Finset.range K, Q J ms (g i) x := by
  induction J generalizing ms x with
  | nil => simpa only [Q] using hf x
  | cons T J ih =>
    cases ms with
    | nil => simpa only [Q] using hf x
    | cons M ms =>
      rcases M.eq_zero_or_pos with rfl | hM
      · simpa [Q, avg] using hc
      have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
      have h_inv := inv_nonneg.mpr hM'.le
      simp only [Q, avg, abs_mul, abs_of_nonneg h_inv]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun m _ => ih ms (T^[m+1] x))) h_inv).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_comm, mul_add, inv_mul_cancel_left₀ hM'.ne', Finset.mul_sum]

-- Round down to the preceding mesh point. The second inequality expresses
-- the relative error with no division or rounding on the right.
private lemma mesh_cover {C : ℝ} (hC : 1 ≤ C) {q N n : ℕ} (hq : 0 < q)
    (hn : n ∈ band C N) :
    ∃ i ∈ Finset.range (⌈C⌉₊ * q + 1), N + (N / q + 1) * i ≤ n ∧
      (n - (N + (N / q + 1) * i)) * q ≤ n := by
  obtain ⟨hNn, hnC⟩ := Finset.mem_Icc.mp hn
  have hu : n ≤ ⌈C⌉₊ * N := by
    have hc : 0 ≤ C := zero_le_one.trans hC
    have h' : (n : ℝ) ≤ max (N : ℝ) (⌊C * N⌋₊ : ℝ) := by exact_mod_cast hnC
    have hn' : (n : ℝ) ≤ C * N :=
      h'.trans (max_le (le_mul_of_one_le_left (by positivity) hC) (Nat.floor_le (by positivity)))
    exact_mod_cast hn'.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg N))
  let d := N / q + 1
  refine ⟨(n - N) / d, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_of_le_mul ?_)),
    ?_, ?_⟩
  · calc
      n - N ≤ ⌈C⌉₊ * N := (Nat.sub_le _ _).trans hu
      _ ≤ ⌈C⌉₊ * (q * d) := Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ N hq).le
      _ = d * (⌈C⌉₊ * q) := by ac_rfl
  · exact (Nat.add_le_add_left (Nat.mul_div_le (n - N) d) N).trans_eq (Nat.add_sub_of_le hNn)
  · have hr : (n - N) % d < N / q + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    have hdiv := Nat.mod_add_div (n - N) d
    have ht : n - (N + d * ((n - N) / d)) ≤ N / q := by omega
    exact (Nat.mul_le_mul_right q ht).trans ((Nat.div_mul_le_self _ _).trans hNn)

variable [MeasurableSpace X] {μ : Measure X}
  {J : List (X → X)} {a : List (Slot X)} {L : X → ℂ}

private lemma mesh_term_le {D : ℝ} (hD : 0 ≤ D) (ha : ∀ i ∈ a, ∀ y, ‖i.f y‖ ≤ D)
    (n : ℕ) (x : X) : ‖term a n x‖ ≤ D ^ a.length := by
  induction a with
  | nil => simp [term]
  | cons i a ih =>
    rw [List.forall_mem_cons] at ha
    simp only [term, List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (ha.1 _) (ih ha.2) (norm_nonneg _) hD

/-- The uniform endpoint estimate for the products in `A`. -/
theorem A_mesh_endpoint_le {D : ℝ} (hD : 0 ≤ D)
    (ha : ∀ i ∈ a, ∀ y, ‖i.f y‖ ≤ D) (x : X) (m n : ℕ) :
    ‖A a m x - A a n x‖ ≤
      2 * D ^ a.length * |(m : ℝ) - n| / (max m n : ℕ) := by
  simpa only [A, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast] using
    cesaro_endpoint_le (u := fun k => term a (k + 1) x)
      (fun k => mesh_term_le hD ha (k + 1) x) m n

/-- Quantitative finite mesh bound. The maximizing length may vary with
the spatial point. The list of comparison lengths does not. -/
theorem Q_error_mesh_le {D C : ℝ} (hD : 0 ≤ D) (ha : ∀ i ∈ a, ∀ y, ‖i.f y‖ ≤ D)
    (hC : 1 ≤ C) {q : ℕ} (hq : 0 < q) (J : List (X → X)) (ms : List ℕ)
    (L : X → ℂ) (N : ℕ) (x : X) :
    |Q J ms (bandDeviation a L C N) x| ≤ 2 * D ^ a.length / q +
      ∑ i ∈ Finset.range (⌈C⌉₊ * q + 1),
        Q J ms (fun y => ‖A a (N + (N / q + 1) * i) y - L y‖) x := by
  refine mesh_Q_bound (g := fun i y => ‖A a (N + (N / q + 1) * i) y - L y‖)
    (by positivity) ?_ J ms x
  intro y
  have hband : (band C N).Nonempty :=
    ⟨N, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_mem_eq_sup' hband (fun n => ‖A a n y - L y‖)
  obtain ⟨i, hi, hp, hnp⟩ := mesh_cover hC hq hn
  let p := N + (N / q + 1) * i
  have hδ : ‖A a n y - A a p y‖ ≤ 2 * D ^ a.length / q := by
    refine (A_mesh_endpoint_le hD ha y n p).trans ?_
    rw [max_eq_left hp, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hp))]
    by_cases hz : n = 0
    · rw [hz, Nat.cast_zero, div_zero]
      positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc (2 * D ^ a.length)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Nat.cast_sub hp]
    exact_mod_cast hnp
  rw [bandDeviation, bandMax, hmax, abs_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A a p y) _).trans
    (add_le_add hδ (Finset.single_le_sum
      (f := fun j => ‖A a (N + (N / q + 1) * j) y - L y‖) (fun _ _ => norm_nonneg _) hi))

/-- The finite mesh upgrade is pointwise. The same starting point works
for every fixed finite band factor. -/
theorem joint_error_of_joint_mesh (ha : Bdd a) {C : ℝ} (hC : 1 ≤ C) {x : X}
    (h : Joint J.length (fun N ms => Q J ms (fun y => ‖A a N y - L y‖) x)) :
    Joint J.length (fun N ms => Q J ms (bandDeviation a L C N) x) := by
  obtain ⟨B, hB⟩ := ha
  let D := max 0 B
  have hD : 0 ≤ D := le_max_left _ _
  have ha' : ∀ i ∈ a, ∀ y, ‖i.f y‖ ≤ D :=
    fun i hi y => (hB i hi y).trans (le_max_right _ _)
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_gt (2 * D ^ a.length / (ε / 2))
  have hqr : 0 < (q : ℝ) := lt_of_le_of_lt (by positivity) hq
  have hq' : 0 < q := by exact_mod_cast hqr
  have hδ : 2 * D ^ a.length / q < ε / 2 :=
    (div_lt_iff₀ hqr).mpr ((div_lt_iff₀' (by positivity)).mp hq)
  let K := ⌈C⌉₊ * q + 1
  have hK : 0 < (K : ℝ) := by unfold K; positivity
  obtain ⟨R, hR⟩ := h (ε / 2 / K) (by positivity)
  refine ⟨R, fun N hN ms hms => ?_⟩
  refine (Q_error_mesh_le hD ha' hC hq' J ms L N x).trans_lt ?_
  calc
    _ < ε / 2 + (∑ _i ∈ Finset.range K, ε / 2 / K) := by
      refine add_lt_add_of_lt_of_le hδ (Finset.sum_le_sum ?_)
      intro i _
      exact (le_abs_self _).trans (hR _ (hN.trans (Nat.le_add_right N _)) ms hms).le
    _ = ε := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hK.ne', add_halves]

/-- Section 2, finite mesh upgrade from individual lengths to `Result`. -/
theorem result_of_joint_mesh (ha : Bdd a)
    (h : ∀ᵐ x ∂μ, Joint J.length (fun N ms =>
      Q J ms (fun y => ‖A a N y - L y‖) x)) :
    Result μ J a L := by
  intro C hC
  filter_upwards [h] with x hx using joint_error_of_joint_mesh ha hC hx

end Spatial
