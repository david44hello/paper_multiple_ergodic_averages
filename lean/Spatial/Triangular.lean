-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Data.Nat.Dist
public import Spatial.Defs.Core
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

private def triangularUpper (b : ℕ → ℝ) (m n : ℕ) : ℝ :=
  if m < n then b (n - m) else 0

private lemma triangular_upper_row (b : ℕ → ℝ) (m H : ℕ) :
    (∑ n ∈ Finset.range H, triangularUpper b m n) =
      ∑ k ∈ Finset.range (H - (m + 1)), b (k + 1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : m < H
    · rw [show H.succ - (m + 1) = (H - (m + 1)) + 1 by omega,
          Finset.sum_range_succ, triangularUpper, ite_eq_left h,
          show H - m = H - (m + 1) + 1 by omega]
    · rw [triangularUpper, ite_eq_right h, add_zero,
          show H.succ - (m + 1) = H - (m + 1) by omega]

private lemma triangular_entry (b : ℕ → ℝ) (m n : ℕ) :
    b (Nat.dist m n) =
      (if n = m then b 0 else 0) +
        triangularUpper b m n + triangularUpper b n m := by
  rcases lt_trichotomy m n with h | h | h
  · simp [triangularUpper, Nat.dist, h, h.ne', not_lt.mpr h.le,
      Nat.sub_eq_zero_of_le h.le]
  · subst n
    simp [triangularUpper, Nat.dist]
  · simp [triangularUpper, Nat.dist, h, h.ne, not_lt.mpr h.le,
      Nat.sub_eq_zero_of_le h.le]

private lemma triangular_upper_bound (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (H : ℕ) :
    (∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, triangularUpper b m n) ≤
      (H : ℝ) * ∑ k ∈ Finset.range H, b (k + 1) := by
  calc
    _ ≤ ∑ _m ∈ Finset.range H, ∑ k ∈ Finset.range H, b (k + 1) := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [triangular_upper_row]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (Nat.sub_le H (m + 1))
      · exact fun k _ _ => hb (k + 1)
    _ = _ := by simp

private lemma triangular_bound (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (H : ℕ) :
    (∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, b (Nat.dist m n)) ≤
      (H : ℝ) * (b 0 + (∑ k ∈ Finset.range H, b (k + 1)) +
        (∑ k ∈ Finset.range H, b (k + 1))) := by
  have hdiag :
      (∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H,
        if n = m then b 0 else 0) = (H : ℝ) * b 0 := by
    calc
      _ = ∑ _m ∈ Finset.range H, b 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        simp [hm]
      _ = _ := by simp
  have hu := triangular_upper_bound b hb H
  simp only [triangular_entry b, Finset.sum_add_distrib]
  rw [hdiag, mul_add, mul_add]
  refine add_le_add (add_le_add le_rfl hu) ?_
  rw [Finset.sum_comm]
  exact hu

theorem triangular_vanish (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (h : Tendsto (fun H : ℕ => (H : ℝ)⁻¹ * ∑ n ∈ Finset.range H, b (n+1)) atTop (𝓝 0)) :
    Tendsto (fun H : ℕ => ((H : ℝ)^2)⁻¹ *
      ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, b (Nat.dist m n)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun H : ℕ => (H : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun H : ℕ => (H : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have hbound : Tendsto (fun H : ℕ =>
      (H : ℝ)⁻¹ * b 0 +
      (H : ℝ)⁻¹ * (∑ n ∈ Finset.range H, b (n + 1)) +
      (H : ℝ)⁻¹ * (∑ n ∈ Finset.range H, b (n + 1))) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_add] using ((hinv.mul_const (b 0)).add h).add h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hbound ?_ ?_
  · intro H
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
      Finset.sum_nonneg fun n _ => hb (Nat.dist m n))
  · intro H
    have hcancel : ((H : ℝ)^2)⁻¹ * (H : ℝ) = (H : ℝ)⁻¹ := by
      by_cases hH : (H : ℝ) = 0
      · simp [hH]
      · rw [← inv_pow, pow_two, mul_assoc, inv_mul_cancel₀ hH, mul_one]
    calc
      _ ≤ ((H : ℝ)^2)⁻¹ *
          ((H : ℝ) * (b 0 + (∑ k ∈ Finset.range H, b (k + 1)) +
            (∑ k ∈ Finset.range H, b (k + 1)))) :=
        mul_le_mul_of_nonneg_left (triangular_bound b hb H) (by positivity)
      _ = _ := by
        rw [← mul_assoc, hcancel, mul_add, mul_add]

end Spatial
