-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.Means
public import Spatial.Mesh

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Spatial
variable {X : Type*}

-- The tail in the insertion estimate need not have positive or even matching lengths.
private lemma prefix_Q_bound {g : X → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (J : List (X → X)) (ms : List ℕ) (x : X) : |Q J ms g x| ≤ 1 := by
  induction J generalizing ms x with
  | nil => exact hg x
  | cons U J ih =>
    cases ms with
    | nil => exact hg x
    | cons L ms =>
      rcases L.eq_zero_or_pos with rfl | hL
      · simp [Q, avg]
      have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
      rw [Q, avg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hL'.le), inv_mul_le_iff₀ hL']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum (fun i _ => ih ms (U^[i+1] x))).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

private lemma prefix_Q_iterate {T : X → X} {J : List (X → X)}
    (hc : ∀ U ∈ J, Function.Commute T U) (ms : List ℕ) (g : X → ℝ) (k : ℕ) (x : X) :
    Q J ms (fun y => g (T^[k] y)) x = Q J ms g (T^[k] x) := by
  induction J generalizing ms x with
  | nil => rfl
  | cons U J ih =>
    cases ms with
    | nil => rfl
    | cons L ms =>
      have hc' : ∀ V ∈ J, Function.Commute T V :=
        fun V hV => hc V (List.mem_cons_of_mem _ hV)
      have hTU : ∀ n y, T^[k] (U^[n] y) = U^[n] (T^[k] y) :=
        fun n => (hc U List.mem_cons_self).iterate_iterate k n
      simp only [Q, avg, ih hc', hTU]

-- Keep hM in the interface although the mesh estimate covers M = 0 as well.
set_option linter.unusedVariables false in
/-- Commute the inserted mean through the tail, then estimate the boundary
of the first averaging interval. -/
theorem Q_insert_avg {T : X → X} {J : List (X → X)}
    (hc : ∀ U ∈ J, Function.Commute T U) {g : X → ℝ} (hg : ∀ x, |g x| ≤ 1)
    {M H : ℕ} (hM : 0 < M) (hH : 0 < H) (ms : List ℕ) (x : X) :
    |Q (T :: J) (M :: ms) (avg T H g) x - Q (T :: J) (M :: ms) g x| ≤
      2 * (H : ℝ) / M := by
  have he : Q J ms (avg T H g) = avg T H (Q J ms g) := by
    funext y
    unfold avg
    rw [Means.mul, Means.sum J ms _ (fun i z => g (T^[i+1] z))]
    simp only [prefix_Q_iterate hc]
  rw [Q, Q, he]
  simpa only [mul_one] using avg_mesh_insert_le (prefix_Q_bound hg J ms) T M hH x

/-- The affine lower bound for the square is exact at the mean. -/
theorem Q_sq_le {J : List (X → X)} {ms : List ℕ} (hms : Sides J.length 1 ms)
    (g : X → ℝ) (x : X) :
    (Q J ms g x) ^ 2 ≤ Q J ms (fun y => (g y) ^ 2) x := by
  let a := Q J ms g x
  have h := Means.mono J ms (f := fun y => (2 * a) * g y)
    (g := fun y => (g y) ^ 2 + a ^ 2) (fun y => by nlinarith only [sq_nonneg (g y - a)]) x
  rw [Means.mul, Means.add, Means.const J ms hms] at h
  dsimp [a] at h
  linarith only [h]

end Spatial
