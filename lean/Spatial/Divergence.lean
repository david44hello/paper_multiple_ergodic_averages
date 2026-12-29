-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.Shift
public import Spatial.Sharp
public import Spatial.Padding
public import Spatial.Means

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace Spatial

variable {d : ℕ} [NeZero d]

/-- The inner length is shortened by one exactly when its direction occurs twice. -/
def sharpN (inside : Bool) (v : Fin d → ℕ) : ℕ :=
  if inside then v 0 - 1 else v 0

/-- All other spatial lengths are the corresponding coordinates of the site. -/
def sharpSides (inside : Bool) (v : Fin d → ℕ) : List ℕ :=
  let ms := (List.finRange d).tail.map v
  if inside then sharpN inside v :: ms else ms

theorem sharp_lengths (inside : Bool) (v : Fin d → ℕ) {D : ℕ} (hv : ∀ i, D + 1 ≤ v i) :
    D ≤ sharpN inside v ∧ Sides (dirs (sharpJ d inside)).length D (sharpSides inside v) := by
  have hN : D ≤ sharpN inside v := by
    have := hv 0
    unfold sharpN
    split <;> omega
  have hs : ∀ m ∈ (List.finRange d).tail.map v, D ≤ m := by
    intro m hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact (Nat.le_succ D).trans (hv i)
  refine ⟨hN, ?_, ?_⟩
  · cases inside <;> simp [sharpSides, dirs, sharpJ, sharpTail]
  · cases inside with
    | false => exact hs
    | true => exact List.forall_mem_cons.mpr ⟨hN, hs⟩

private theorem sharp_finRange (d : ℕ) [NeZero d] :
    List.finRange d = 0 :: (List.finRange d).tail := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d => simp [List.finRange_succ]

private theorem sharp_site_sum (v : Fin d → ℕ) :
    Pi.single 0 (v 0 : ℤ) + ((List.finRange d).tail.map (fun j => Pi.single j (v j : ℤ))).sum =
      (fun i => (v i : ℤ)) := by
  have h : (∑ i, Pi.single i (v i : ℤ)) = (fun i => (v i : ℤ)) := by
    funext i
    rw [Finset.sum_apply, Fintype.sum_pi_single]
  rw [Fin.sum_univ_def, sharp_finRange] at h
  simpa only [List.map_cons, List.sum_cons] using h

/-- A positive interval average retains any one summand with its full weight. -/
private theorem sharp_avg_hit {X : Type*} (T : X → X) (f : X → ℝ) (x : X)
    {t M : ℕ} (ht : 0 < t) (htM : t ≤ M) (h : ∀ m, 0 ≤ f (T^[m] x)) :
    f (T^[t] x) / M ≤ avg T M f x := by
  rw [avg, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hmem : t - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  simpa only [Nat.sub_add_cancel ht] using
    Finset.single_le_sum (f := fun m => f (T^[m+1] x)) (fun m _ => h (m+1)) hmem

omit [NeZero d] in
private theorem sharp_prod_nonneg (v : Fin d → ℕ) (js : List (Fin d)) :
    0 ≤ (js.map (fun k => (v k : ℝ))).prod := by
  apply List.prod_nonneg
  intro a ha
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
  positivity

/-- Retain the endpoint in every listed direction and time t in the inner average.
At each induction step the same bound for a translated array also gives the
nonnegativity of every omitted summand. -/
private theorem sharp_box_hit (v : Fin d → ℕ) (hv : ∀ i, 0 < v i)
    {N t : ℕ} (ht : 0 < t) (htN : t ≤ N) (js : List (Fin d))
    {x : SharpSpace d} (hx : ∀ w, 0 ≤ x w) :
    x (Pi.single 0 (t : ℤ) + (js.map (fun j => Pi.single j (v j : ℤ))).sum) / N /
        (js.map (fun j => (v j : ℝ))).prod ≤
      Q (js.map (fun j => ⇑(sharpShift j))) (js.map v)
        (avg (sharpShift (0 : Fin d)) N (fun y => y 0)) x := by
  induction js generalizing x with
  | nil =>
    simp only [List.map_nil, List.sum_nil, add_zero, List.prod_nil, div_one, Q]
    have h := sharp_avg_hit (sharpShift (0 : Fin d)) (fun y => y 0) x ht htN
      (fun m => by rw [sharpShift_iterate]; exact hx _)
    simpa only [sharpShift_iterate, zero_add] using h
  | cons j js ih =>
    have step (m : ℕ) := ih (x := (sharpShift j)^[m] x)
      (fun w => by rw [sharpShift_iterate]; exact hx _)
    simp only [sharpShift_iterate] at step
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Q]
    rw [← add_assoc, add_right_comm, mul_comm (v j : ℝ), div_mul_eq_div_div]
    refine (div_le_div_of_nonneg_right (step (v j)) (by positivity)).trans ?_
    apply sharp_avg_hit _ _ _ (hv j) le_rfl
    intro m
    exact (div_nonneg (div_nonneg (hx _) (by positivity)) (sharp_prod_nonneg v js)).trans (step m)

private theorem sharp_avg_lower {X : Type*} {T : X → X} {f : X → ℝ} {x : X}
    {M : ℕ} {c : ℝ} (hM : 0 < M) (h : ∀ m ∈ Finset.range M, c ≤ f (T^[m+1] x)) :
    c ≤ avg T M f x := by
  calc
    c = (M : ℝ)⁻¹ * ∑ _m ∈ Finset.range M, c := by simp [nsmul_eq_mul, hM.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

/-- The exact contribution of the specified site gives a lower bound for the
rectangular mean. In the repeated direction, each of the N outer indices
m+1 hits the site at inner index N-m, so its weight is 1/N. -/
theorem sharp_average_lower (inside : Bool) {x : SharpSpace d} (hx : ∀ w, 0 ≤ x w)
    (v : Fin d → ℕ) (hv : ∀ i, 2 ≤ v i) :
    x (fun i => (v i : ℤ)) / sharpN inside v /
        ((List.finRange d).tail.map (fun j => (v j : ℝ))).prod ≤
      Q (dirs (sharpJ d inside)) (sharpSides inside v)
        (avg (sharpShift (0 : Fin d)) (sharpN inside v) (fun y => y 0)) x := by
  have hv' (i : Fin d) : 0 < v i := lt_of_lt_of_le (by decide) (hv i)
  rw [sharp_dirs]
  cases inside with
  | false =>
    have h := sharp_box_hit v hv' (hv' 0) le_rfl (List.finRange d).tail hx
    rw [sharp_site_sum] at h
    exact h
  | true =>
    have hN : 0 < sharpN true v := Nat.sub_pos_of_lt (hv 0)
    have hs : sharpN true v + 1 = v 0 := Nat.sub_add_cancel (hv' 0)
    rw [show sharpIndices d true = 0 :: (List.finRange d).tail from sharp_finRange d,
      List.map_cons]
    change _ ≤ avg (sharpShift (0 : Fin d)) (sharpN true v)
      (Q ((List.finRange d).tail.map (fun j => ⇑(sharpShift j)))
        ((List.finRange d).tail.map v)
        (avg (sharpShift (0 : Fin d)) (sharpN true v) (fun y => y 0))) x
    apply sharp_avg_lower hN
    intro m hm
    have hm' := Finset.mem_range.mp hm
    have he : sharpN true v - m + (m+1) = v 0 := by omega
    have h := sharp_box_hit v hv' (Nat.sub_pos_of_lt hm') (Nat.sub_le _ _)
      (List.finRange d).tail (x := (sharpShift 0)^[m+1] x)
      (fun w => by rw [sharpShift_iterate]; exact hx _)
    rw [sharpShift_iterate, add_right_comm, ← Pi.single_add, ← Nat.cast_add, he,
      sharp_site_sum] at h
    exact h

/-- The volume-normalized site value minus the mean is a lower bound for the
spatial mean of the absolute error at C = 1. -/
theorem sharp_site_lower (inside : Bool) (r : ℕ) {x : SharpSpace d} (hx : ∀ w, 0 ≤ x w)
    (v : Fin d → ℕ) (hv : ∀ i, 2 ≤ v i) :
    x (fun i => (v i : ℤ)) / (∏ i, (v i : ℝ)) - sharpMean d ≤
      Q (dirs (sharpJ d inside)) (sharpSides inside v)
        (bandDeviation (sharpSlots d inside r) (sharpLimit d) 1 (sharpN inside v)) x := by
  obtain ⟨hN, hs⟩ := sharp_lengths inside v (D := 1) hv
  have hN' : (0 : ℝ) < sharpN inside v := Nat.cast_pos.mpr hN
  have hle : (sharpN inside v : ℝ) ≤ v 0 := by
    apply Nat.cast_le.mpr
    unfold sharpN
    split <;> omega
  have hA : x (fun i => (v i : ℤ)) / (∏ i, (v i : ℝ)) ≤
      Q (dirs (sharpJ d inside)) (sharpSides inside v)
        (avg (sharpShift (0 : Fin d)) (sharpN inside v) (fun y => y 0)) x := by
    rw [Fin.prod_univ_def, sharp_finRange, List.map_cons, List.prod_cons, div_mul_eq_div_div]
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (hx _) hN' hle)
      (sharp_prod_nonneg v _)).trans (sharp_average_lower inside hx v hv)
  have hpoint (y : SharpSpace d) :
      avg (sharpShift (0 : Fin d)) (sharpN inside v) (fun z => z 0) y ≤
        bandDeviation (sharpSlots d inside r) (sharpLimit d) 1 (sharpN inside v) y + sharpMean d := by
    rw [error_one, sharp_A, sharpLimit, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  have h := hA.trans (Means.mono _ _ hpoint x)
  rw [Means.add, Means.const _ _ hs] at h
  exact sub_le_iff_le_add.mpr h

/-- Section 5 sharpness, for either placement of the distinguished input.
On one full-measure set the spatial mean of the absolute error exceeds
every threshold on rectangles with every length arbitrarily large. -/
theorem sharp_divergence (hd : 2 ≤ d) (inside : Bool) (r : ℕ) :
    ∀ᵐ x ∂sharpMeasure d, ∀ B : ℝ, ∀ D : ℕ, ∃ N ≥ D, ∃ ms,
      Sides (dirs (sharpJ d inside)).length D ms ∧
      B < Q (dirs (sharpJ d inside)) ms (bandDeviation (sharpSlots d inside r) (sharpLimit d) 1 N) x := by
  filter_upwards [sharp_nonneg d, sharp_large hd] with x hx hlarge B D
  obtain ⟨v, hv, hh⟩ := hlarge (B + sharpMean d) (max (D + 1) 2)
  obtain ⟨hN, hs⟩ := sharp_lengths inside v (D := D) (fun i => (le_max_left _ _).trans (hv i))
  have hv' (i : Fin d) : 2 ≤ v i := (le_max_right _ _).trans (hv i)
  have hp : 0 < ∏ i, (v i : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (hv' i))
  refine ⟨sharpN inside v, hN, sharpSides inside v, hs, ?_⟩
  exact (lt_sub_iff_add_lt.mpr ((lt_div_iff₀ hp).mpr hh)).trans_le
    (sharp_site_lower inside r hx v hv')

end Spatial
