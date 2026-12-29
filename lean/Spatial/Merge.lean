-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

private theorem shifted_sum_le (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (L K a : ℕ) (ha : a < K) :
    (∑ i ∈ Finset.range L, f (i + a + 1)) ≤
      ∑ i ∈ Finset.range (L + K), f i := by
  let e : ℕ ↪ ℕ :=
    ⟨fun i => i + a + 1, by
      intro i j hij
      change i + a + 1 = j + a + 1 at hij
      omega⟩
  have hs : (Finset.range L).map e ⊆ Finset.range (L + K) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    rw [Finset.mem_range] at hi ⊢
    change i + a + 1 < L + K
    omega
  have h : (∑ i ∈ (Finset.range L).map e, f i) ≤
      ∑ i ∈ Finset.range (L + K), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf i)
  rw [Finset.sum_map] at h
  exact h

private theorem merge_rows_le (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (M N : ℕ) :
    (∑ m ∈ Finset.range M, ∑ n ∈ Finset.range N, f (n + m + 1)) ≤
      (M : ℝ) * ∑ k ∈ Finset.range (N + M), f k := by
  calc
    _ ≤ ∑ _m ∈ Finset.range M, ∑ k ∈ Finset.range (N + M), f k := by
      apply Finset.sum_le_sum
      intro m hm
      exact shifted_sum_le f hf N M m (Finset.mem_range.mp hm)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem merge_cols_le (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (M N : ℕ) :
    (∑ m ∈ Finset.range M, ∑ n ∈ Finset.range N, f (n + m + 1)) ≤
      (N : ℝ) * ∑ k ∈ Finset.range (N + M), f k := by
  calc
    _ = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range M, f (m + n + 1) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro m _
      rw [Nat.add_comm n m]
    _ ≤ (N : ℝ) * ∑ k ∈ Finset.range (M + N), f k :=
      merge_rows_le f hf N M
    _ = _ := by rw [Nat.add_comm M N]

private theorem merge_normalize (M N s a : ℝ) (hM : 0 < M) (hN : 0 < N)
    (hr : s ≤ M * a) (hc : s ≤ N * a) :
    M⁻¹ * (N⁻¹ * s) ≤ 2 * ((N + M)⁻¹ * a) := by
  have hsum : (N + M) * s ≤ 2 * (M * N * a) := by
    calc
      _ = N * s + M * s := by ring
      _ ≤ N * (M * a) + M * (N * a) :=
        add_le_add (mul_le_mul_of_nonneg_left hr hN.le)
          (mul_le_mul_of_nonneg_left hc hM.le)
      _ = _ := by ring
  have hNM : 0 < N + M := add_pos hN hM
  field_simp
  nlinarith only [hsum]

theorem merge_direction {X : Type*} (T : X → X) (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) (x : X) :
    avg T M (avg T N g) x ≤ 2 * avg T (N+M) g x := by
  let f : ℕ → ℝ := fun k => g (T^[k+1] x)
  have hf : ∀ k, 0 ≤ f k := fun k => hg (T^[k+1] x)
  have heq (n m : ℕ) :
      g (T^[n+1] (T^[m+1] x)) = f (n + m + 1) := by
    unfold f
    rw [← Function.iterate_add_apply,
      show n + 1 + (m + 1) = n + m + 1 + 1 by omega]
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  simp only [avg, heq, ← Finset.mul_sum, Nat.cast_add]
  exact merge_normalize (M : ℝ) (N : ℝ) _ _ hM' hN'
    (merge_rows_le f hf M N) (merge_cols_le f hf M N)

end Spatial
