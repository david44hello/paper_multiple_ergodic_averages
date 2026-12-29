-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Chebyshev
public import Spatial.Defs.Core

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
namespace Spatial

/-! The finite Gram estimate for the centered part of §4.2. -/

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The two shifts change the input but keep its original direction. -/
def gramSlot (j : Slot X) (m m' : ℕ) (l : Slot X) : Slot X :=
  ⟨l.T, fun y => l.f ((gramU j l)^[m] y) * conj (l.f ((gramU j l)^[m'] y))⟩

/-- The lower-order list for which the Gram entry is exactly `A`. -/
def gram (j : Slot X) (rest : List (Slot X)) (m m' : ℕ) : List (Slot X) :=
  rest.map (gramSlot j m m')

variable {j : Slot X} {rest : List (Slot X)}

@[simp] theorem dirs_gram (j : Slot X) (rest : List (Slot X)) (m m' : ℕ) :
    dirs (gram j rest m m') = dirs rest := by
  simp [dirs, gram, Function.comp_def, gramSlot]

@[simp] theorem gram_length (j : Slot X) (rest : List (Slot X)) (m m' : ℕ) :
    (gram j rest m m').length = rest.length := by
  simp [gram]

theorem gram_sublist {s : List (Slot X)} (hs : s.Sublist rest) (j : Slot X) (m m' : ℕ) :
    (gram j s m m').Sublist (gram j rest m m') :=
  hs.map (gramSlot j m m')

theorem gram_system (hs : System μ (j :: rest)) (m m' : ℕ) :
    System μ (gram j rest m m') := by
  constructor
  · intro a ha
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hp, hf⟩ := hs.1 l (List.mem_cons_of_mem _ hl)
    have hu : Measurable (gramU j l) := j.T.measurable.comp l.T.symm.measurable
    exact ⟨hp, (hf.comp (hu.iterate m)).mul
      (Complex.continuous_conj.measurable.comp (hf.comp (hu.iterate m')))⟩
  · intro a ha b hb
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    exact hs.2 l (List.mem_cons_of_mem _ hl) k (List.mem_cons_of_mem _ hk)

theorem gram_unit (hb : ∀ l ∈ j :: rest, ∀ y, ‖l.f y‖ ≤ 1) (m m' : ℕ) :
    ∀ l ∈ gram j rest m m', ∀ y, ‖l.f y‖ ≤ 1 := by
  intro a ha y
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
  have h := hb l (List.mem_cons_of_mem _ hl)
  simp only [gramSlot, norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h _)).trans (h _)

/-- The product `u_m(t,x)` over the remaining inputs after shifting the time origin. -/
def gramRow (j : Slot X) (rest : List (Slot X)) (m t : ℕ) (x : X) : ℂ :=
  (rest.map (fun l => l.f ((gramU j l)^[m] (l.T^[t] x)))).prod

theorem term_gram (j : Slot X) (rest : List (Slot X)) (m m' t : ℕ) (x : X) :
    term (gram j rest m m') t x =
      gramRow j rest m t x * conj (gramRow j rest m' t x) := by
  simp only [term, gram, gramSlot, gramRow, List.map_map, Function.comp_def,
    List.prod_map_mul, map_list_prod]

private theorem gramU_shift {l : Slot X} (h : Function.Commute j.T l.T) (m n : ℕ) (x : X) :
    (gramU j l)^[m] (l.T^[m+n] x) = l.T^[n] (j.T^[m] x) := by
  have hc : Function.Commute (gramU j l) l.T := by
    intro y
    change j.T (l.T.symm (l.T y)) = l.T (j.T (l.T.symm y))
    rw [← h (l.T.symm y), l.T.apply_symm_apply, l.T.symm_apply_apply]
  have hcancel : gramU j l ∘ l.T = j.T := by
    ext y
    simp [gramU]
  rw [Function.iterate_add_apply]
  change ((gramU j l)^[m] ∘ l.T^[m]) (l.T^[n] x) = _
  rw [← hc.comp_iterate, hcancel]
  exact h.iterate_iterate m n x

private theorem gram_shift_term (hs : System μ (j :: rest)) (m n : ℕ) (x : X) :
    term (j :: rest) n (j.T^[m] x) =
      j.f (j.T^[m+n] x) * gramRow j rest m (m+n) x := by
  simp only [term, List.map_cons, List.prod_cons, gramRow]
  have ht : j.T^[n] (j.T^[m] x) = j.T^[m+n] x := by
    rw [Nat.add_comm, Function.iterate_add_apply]
  rw [ht]
  refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun l hl => ?_))
  rw [gramU_shift (hs.2 j List.mem_cons_self l (List.mem_cons_of_mem _ hl))]

private theorem gramRow_unit (hb : ∀ l ∈ rest, ∀ y, ‖l.f y‖ ≤ 1)
    (j : Slot X) (m t : ℕ) (x : X) : ‖gramRow j rest m t x‖ ≤ 1 := by
  induction rest with
  | nil => simp [gramRow]
  | cons l ls ih =>
    change ‖l.f ((gramU j l)^[m] (l.T^[t] x)) * gramRow j ls m t x‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb l List.mem_cons_self _)).trans
      (ih fun k hk => hb k (List.mem_cons_of_mem _ hk))

/-- Split the sum up to `m + N` in both orders. This works even if `N < m`. -/
private theorem gram_shift_sum (g : ℕ → ℂ) (hg : ∀ t, ‖g t‖ ≤ 1) (N m : ℕ) :
    ‖(∑ t ∈ Finset.range N, g (m+t)) - ∑ t ∈ Finset.range N, g t‖ ≤ 2 * (m : ℝ) := by
  have bound (a : ℕ) : ‖∑ t ∈ Finset.range m, g (a+t)‖ ≤ (m : ℝ) := by
    calc
      _ ≤ ∑ _t ∈ Finset.range m, (1 : ℝ) := norm_sum_le_of_le _ fun _ _ => hg _
      _ = _ := by simp
  have split : (∑ t ∈ Finset.range N, g (m+t)) - ∑ t ∈ Finset.range N, g t =
      (∑ t ∈ Finset.range m, g (N+t)) - ∑ t ∈ Finset.range m, g t := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, add_comm (∑ t ∈ Finset.range m, g (N+t)),
      ← Finset.sum_range_add, ← Finset.sum_range_add, Nat.add_comm]
  rw [split, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (bound N) (by simpa using bound 0))

/-- Reindex `t = n + m` in the shifted average. Both intervals start at one. -/
theorem gram_reindex (hs : System μ (j :: rest))
    (hb : ∀ l ∈ j :: rest, ∀ y, ‖l.f y‖ ≤ 1) (N m : ℕ) (x : X) :
    ‖A (j :: rest) N (j.T^[m] x) - (N : ℂ)⁻¹ *
      ∑ t ∈ Finset.range N, j.f (j.T^[t+1] x) * gramRow j rest m (t+1) x‖ ≤
      2 * (m : ℝ) / N := by
  let g (t : ℕ) := j.f (j.T^[t+1] x) * gramRow j rest m (t+1) x
  have hg (t : ℕ) : ‖g t‖ ≤ 1 := by
    dsimp [g]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb j List.mem_cons_self _)).trans
      (gramRow_unit (fun l hl => hb l (List.mem_cons_of_mem _ hl)) j m (t+1) x)
  have heq : A (j :: rest) N (j.T^[m] x) =
      (N : ℂ)⁻¹ * ∑ t ∈ Finset.range N, g (m+t) := by
    unfold A
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun t _ => ?_)
    rw [gram_shift_term hs]
    rfl
  rw [heq, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv,
    mul_comm (2 * (m : ℝ))]
  exact mul_le_mul_of_nonneg_left (gram_shift_sum g hg N m) (by positivity)

section CauchySchwarz
open Finset

private theorem gram_phase (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ hz⟩
  rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]

/-- Expand the square in time before taking absolute values of the Gram entries. -/
private theorem gram_energy (u : ℕ → ℕ → ℂ) (c : ℕ → ℂ) (hc : ∀ m, ‖c m‖ = 1) (N H : ℕ) :
    (∑ t ∈ range N, ‖∑ m ∈ range H, c m * u m t‖ ^ 2) ≤
      ∑ m ∈ range H, ∑ m' ∈ range H, ‖∑ t ∈ range N, u m t * conj (u m' t)‖ := by
  have expand :
      ((∑ t ∈ range N, ‖∑ m ∈ range H, c m * u m t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ range H, ∑ m' ∈ range H,
          (c m * conj (c m')) * ∑ t ∈ range N, u m t * conj (u m' t) := by
    rw [Complex.ofReal_sum]
    calc
      _ = ∑ t ∈ range N, ∑ m ∈ range H, ∑ m' ∈ range H,
          (c m * conj (c m')) * (u m t * conj (u m' t)) := by
        refine sum_congr rfl fun t _ => ?_
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
        refine sum_congr rfl fun m _ => sum_congr rfl fun m' _ => ?_
        rw [map_mul, mul_mul_mul_comm]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [sum_comm]
        simp_rw [mul_sum]
  rw [← Complex.norm_of_nonneg (r := ∑ t ∈ range N, ‖∑ m ∈ range H, c m * u m t‖ ^ 2)
    (by positivity), expand]
  refine norm_sum_le_of_le _ fun m _ => norm_sum_le_of_le _ fun m' _ => ?_
  simp only [norm_mul, Complex.norm_conj, hc, one_mul, le_refl]

/-- Choose a phase for each row sum. After interchanging the two sums, the
common factor is bounded by one and Cauchy-Schwarz applies in `t`. -/
private theorem gram_sum_sq (f : ℕ → ℂ) (u : ℕ → ℕ → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) (N H : ℕ) :
    (∑ m ∈ range H, ‖∑ t ∈ range N, f t * u m t‖) ^ 2 ≤
      (N : ℝ) * ∑ m ∈ range H, ∑ m' ∈ range H, ‖∑ t ∈ range N, u m t * conj (u m' t)‖ := by
  let z (m : ℕ) := ∑ t ∈ range N, f t * u m t
  choose c hc he using fun m => gram_phase (z m)
  let v (t : ℕ) := ∑ m ∈ range H, c m * u m t
  have hsum : (∑ m ∈ range H, ‖z m‖) ≤ ∑ t ∈ range N, ‖v t‖ := by
    calc
      _ = ‖∑ m ∈ range H, c m * z m‖ := by
        simp_rw [he, ← Complex.ofReal_sum]
        exact (Complex.norm_of_nonneg (by positivity)).symm
      _ = ‖∑ t ∈ range N, f t * v t‖ := by
        simp only [v, z, mul_sum]
        rw [sum_comm]
        exact congrArg norm (sum_congr rfl fun t _ =>
          sum_congr rfl fun m _ => mul_left_comm _ _ _)
      _ ≤ _ := by
        refine norm_sum_le_of_le _ fun t _ => ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hf t)
  calc
    _ ≤ (∑ t ∈ range N, ‖v t‖) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
    _ ≤ (N : ℝ) * ∑ t ∈ range N, ‖v t‖ ^ 2 := by
      simpa only [card_range] using
        sq_sum_le_card_mul_sum_sq (s := range N) (f := fun t => ‖v t‖)
    _ ≤ _ := mul_le_mul_of_nonneg_left (gram_energy u c hc N H) (by positivity)

/-- Normalize both sums. The cancellation identity also holds at `N = 0`. -/
private theorem gram_mean (f : ℕ → ℂ) (u : ℕ → ℕ → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) (N H : ℕ) :
    (H : ℝ)⁻¹ * (∑ m ∈ range H, ‖(N : ℂ)⁻¹ * ∑ t ∈ range N, f t * u m t‖) ≤
      Real.sqrt (((H : ℝ) ^ 2)⁻¹ * ∑ m ∈ range H, ∑ m' ∈ range H,
        ‖(N : ℂ)⁻¹ * ∑ t ∈ range N, u m t * conj (u m' t)‖) := by
  apply Real.le_sqrt_of_sq_le
  simp only [norm_mul, norm_inv, Complex.norm_natCast, ← mul_sum]
  rw [mul_pow, inv_pow, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have cancel : ((N : ℝ)⁻¹) ^ 2 * N = (N : ℝ)⁻¹ := by
    simpa only [inv_inv, sq] using mul_self_mul_inv ((N : ℝ)⁻¹)
  refine (mul_le_mul_of_nonneg_left (gram_sum_sq f u hf N H) (sq_nonneg _)).trans_eq ?_
  rw [← mul_assoc, cancel]

end CauchySchwarz

/-- The finite Gram bound of §4.2. Only the head input is removed. The error
comes from translating the positive time interval by at most `H` steps. -/
theorem avg_norm_A_le_gram (hs : System μ (j :: rest))
    (hb : ∀ l ∈ j :: rest, ∀ y, ‖l.f y‖ ≤ 1) (N H : ℕ) (x : X) :
    avg j.T H (fun y => ‖A (j :: rest) N y‖) x ≤
      2 * (H : ℝ) / N + Real.sqrt (((H : ℝ) ^ 2)⁻¹ *
        ∑ m ∈ Finset.range H, ∑ m' ∈ Finset.range H,
          ‖A (gram j rest (m + 1) (m' + 1)) N x‖) := by
  let f (t : ℕ) := j.f (j.T^[t+1] x)
  let u (m t : ℕ) := gramRow j rest (m+1) (t+1) x
  let b (m : ℕ) := (N : ℂ)⁻¹ * ∑ t ∈ Finset.range N, f t * u m t
  have shift (m : ℕ) (hm : m ∈ Finset.range H) :
      ‖A (j :: rest) N (j.T^[m+1] x)‖ ≤ 2 * (H : ℝ) / N + ‖b m‖ := by
    refine (norm_le_norm_sub_add _ (b m)).trans (add_le_add ?_ le_rfl)
    refine (gram_reindex hs hb N (m+1) x).trans ?_
    have h : m + 1 ≤ H := Finset.mem_range.mp hm
    gcongr
  calc
    _ ≤ (H : ℝ)⁻¹ * ∑ m ∈ Finset.range H, (2 * (H : ℝ) / N + ‖b m‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum shift) (by positivity)
    _ = ((H : ℝ)⁻¹ * H) * (2 * (H : ℝ) / N) +
        (H : ℝ)⁻¹ * ∑ m ∈ Finset.range H, ‖b m‖ := by
      rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc]
    _ ≤ _ := by
      refine add_le_add (mul_le_of_le_one_left (by positivity) inv_mul_le_one) ?_
      simp only [A, term_gram]
      exact gram_mean f u (fun t => hb j List.mem_cons_self _) N H

end Spatial
