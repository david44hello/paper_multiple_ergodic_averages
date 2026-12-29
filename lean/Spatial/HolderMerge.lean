-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Merge

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial
variable {X : Type*}

private theorem holder_avg_nonneg (T : X → X) (M : ℕ)
    {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) (x : X) :
    0 ≤ avg T M g x := by
  unfold avg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hg _)

private theorem holder_Q_nonneg (J : List (X → X)) (ms : List ℕ)
    {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∀ x, 0 ≤ Q J ms g x := by
  induction J generalizing ms with
  | nil =>
      simpa only [Q] using hg
  | cons T J ih =>
      cases ms with
      | nil =>
          simpa only [Q] using hg
      | cons M ms =>
          intro x
          simp only [Q]
          exact holder_avg_nonneg T M (ih ms) x

private theorem holder_avg_comm {S T : X → X} (hc : Function.Commute S T)
    (M N : ℕ) (g : X → ℝ) :
    avg T M (avg S N g) = avg S N (avg T M g) := by
  funext x
  have hiter (i j : ℕ) : S^[i] (T^[j] x) = T^[j] (S^[i] x) := by
    exact (hc.iterate_iterate _ _) x
  simp only [avg, ← Finset.mul_sum, hiter]
  rw [mul_left_comm, Finset.sum_comm]

private theorem holder_Q_comm {J : List (X → X)} {S : X → X}
    (hc : ∀ T ∈ J, Function.Commute S T)
    (ms : List ℕ) (N : ℕ) (g : X → ℝ) :
    Q J ms (avg S N g) = avg S N (Q J ms g) := by
  induction J generalizing ms with
  | nil =>
      simp only [Q]
  | cons T J ih =>
      cases ms with
      | nil =>
          simp only [Q]
      | cons M ms =>
          have hT : Function.Commute S T :=
            hc T (List.mem_cons.mpr (Or.inl rfl))
          have htail : ∀ U ∈ J, Function.Commute S U :=
            fun U hU => hc U (List.mem_cons.mpr (Or.inr hU))
          have hi : Q J ms (avg S N g) = avg S N (Q J ms g) := by
            apply ih
            exact htail
          simp only [Q, hi]
          exact holder_avg_comm hT M N (Q J ms g)

private theorem holder_avg_le_twice (T : X → X) (M : ℕ)
    {f g : X → ℝ} (h : ∀ x, f x ≤ 2 * g x) (x : X) :
    avg T M f x ≤ 2 * avg T M g x := by
  unfold avg
  rw [mul_left_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h _

private theorem holder_merge_pair (S : X → X) (M N : ℕ)
    (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) (x : X) :
    avg S M (avg S N g) x ≤ 2 * avg S (N + M) g x := by
  have hr : 0 ≤ 2 * avg S (N + M) g x :=
    mul_nonneg (by norm_num) (holder_avg_nonneg S (N + M) hg x)
  by_cases hM : M = 0
  · apply le_trans _ hr
    simp [avg, hM]
  by_cases hN : N = 0
  · apply le_trans _ hr
    simp [avg, hN]
  exact merge_direction S M N (Nat.pos_of_ne_zero hM)
    (Nat.pos_of_ne_zero hN) g hg x

private theorem holder_merge_uniform {J : List (X → X)} {S : X → X} (hS : S ∈ J)
    (hc : ∀ T ∈ J, Function.Commute S T) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x)
    (ms : List ℕ) (hm : ms.length = J.length) (N : ℕ) :
    ∃ ns : List ℕ, ns.length = J.length ∧
      ∀ x, Q J ms (avg S N g) x ≤ 2 * Q J ns g x := by
  induction J generalizing ms with
  | nil =>
      simp at hS
  | cons T J ih =>
      cases ms with
      | nil =>
          simp at hm
      | cons M ms =>
          have hlen : ms.length = J.length := Nat.succ.inj hm
          have htail : ∀ U ∈ J, Function.Commute S U :=
            fun U hU => hc U (List.mem_cons.mpr (Or.inr hU))
          rcases List.mem_cons.mp hS with h | h
          · subst T
            refine ⟨(N + M) :: ms, by simp [hlen], ?_⟩
            intro x
            simp only [Q, holder_Q_comm htail ms N g]
            exact holder_merge_pair S M N (Q J ms g)
              (holder_Q_nonneg J ms hg) x
          · obtain ⟨ns, hn, hi⟩ := ih h htail ms hlen
            refine ⟨M :: ns, by simp [hn], ?_⟩
            intro x
            simp only [Q]
            exact holder_avg_le_twice T M hi x

theorem holder_merge {J : List (X → X)} {S : X → X} (hS : S ∈ J)
    (hc : ∀ T ∈ J, Function.Commute S T) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x)
    (x : X) (ms : List ℕ) (hm : ms.length = J.length) (N : ℕ) :
    ∃ ns : List ℕ, ns.length = J.length ∧
      Q J ms (avg S N g) x ≤ 2 * Q J ns g x := by
  obtain ⟨ns, hn, hi⟩ := holder_merge_uniform hS hc hg ms hm N
  exact ⟨ns, hn, hi x⟩

end Spatial
