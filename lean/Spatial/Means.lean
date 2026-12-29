-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Assertions
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

namespace Means
variable {X : Type*} {J : List (X → X)} {ms : List ℕ}

theorem mono (J : List (X → X)) (ms : List ℕ) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) (x : X) : Q J ms f x ≤ Q J ms g x := by
  induction J generalizing ms x with
  | nil => exact h x
  | cons T J ih =>
    cases ms with
    | nil => exact h x
    | cons M ms =>
      simp only [Q, avg]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => ih _ _) (by positivity)

theorem add (J : List (X → X)) (ms : List ℕ) (f g : X → ℝ) (x : X) :
    Q J ms (fun y => f y + g y) x = Q J ms f x + Q J ms g x := by
  induction J generalizing ms x with
  | nil => rfl
  | cons T J ih =>
    cases ms with
    | nil => rfl
    | cons M ms => simp only [Q, avg, ih, Finset.sum_add_distrib, mul_add]

theorem mul (J : List (X → X)) (ms : List ℕ) (c : ℝ) (f : X → ℝ) (x : X) :
    Q J ms (fun y => c * f y) x = c * Q J ms f x := by
  induction J generalizing ms x with
  | nil => rfl
  | cons T J ih =>
    cases ms with
    | nil => rfl
    | cons M ms => simp only [Q, avg, ih, ← Finset.mul_sum, mul_left_comm c]

theorem zero (J : List (X → X)) (ms : List ℕ) (x : X) :
    Q J ms (fun _ => 0) x = 0 := by
  simpa using mul J ms 0 (fun _ => 1) x

theorem pos (J : List (X → X)) (ms : List ℕ) {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ Q J ms f x :=
  (zero J ms x).symm.le.trans (mono J ms h x)

theorem sum {ι : Type*} (J : List (X → X)) (ms : List ℕ)
    (I : Finset ι) (f : ι → X → ℝ) (x : X) :
    Q J ms (fun y => ∑ i ∈ I, f i y) x = ∑ i ∈ I, Q J ms (f i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [zero]
  | @insert i I hi ih => simp only [Finset.sum_insert hi, add, ih]

theorem shrink {s R r : ℕ} {ns : List ℕ} (hs : Sides s R ns) (h : r ≤ R) :
    Sides s r ns := ⟨hs.1, fun m hm => h.trans (hs.2 m hm)⟩

theorem uncons {s R M : ℕ} {ns : List ℕ} (hs : Sides (s+1) R (M::ns)) :
    R ≤ M ∧ Sides s R ns :=
  ⟨hs.2 _ List.mem_cons_self, Nat.succ.inj hs.1, fun m hm => hs.2 m (List.mem_cons_of_mem _ hm)⟩

theorem const (J : List (X → X)) (ms : List ℕ) (hs : Sides J.length 1 ms) (c : ℝ) (x : X) :
    Q J ms (fun _ => c) x = c := by
  induction J generalizing ms x with
  | nil => rfl
  | cons T J ih =>
    cases ms with
    | nil => simp [Sides] at hs
    | cons M ms =>
      obtain ⟨hM, hm⟩ := uncons hs
      have hM' : M ≠ 0 := by omega
      simp [Q, avg, ih _ hm, nsmul_eq_mul, hM']

theorem bound (hs : Sides J.length 1 ms) {f : X → ℝ} {D : ℝ}
    (h : ∀ x, f x ≤ D) (x : X) : Q J ms f x ≤ D :=
  (mono J ms (g := fun _ => D) h x).trans (const J ms hs D x).le

variable [MeasurableSpace X] {μ : Measure X} {a : List (Slot X)}

theorem mp (hs : System μ a) : ∀ T ∈ dirs a, MeasurePreserving T μ μ := by
  intro T hT
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hT
  exact (hs.1 _ hi).1

theorem subsys (hs : System μ a) {b : List (Slot X)} (h : b ⊆ a) : System μ b :=
  ⟨fun i hi => hs.1 i (h hi), fun i hi j hj => hs.2 i (h hi) j (h hj)⟩

theorem meas_term (hs : System μ a) (n : ℕ) : Measurable (term a n) := by
  induction a with
  | nil => exact (measurable_const : Measurable (fun _ : X => (1 : ℂ)))
  | cons i a ih =>
    have h := hs.1 i List.mem_cons_self
    exact (h.2.comp (h.1.measurable.iterate n)).mul
      (ih (subsys hs (List.subset_cons_of_subset i (by exact fun _ h => h))))

theorem meas_A (hs : System μ a) (n : ℕ) : Measurable (A a n) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => meas_term hs (i+1))

theorem bound_term {D : ℝ} (hD : 0 ≤ D) (h : ∀ i ∈ a, ∀ x, ‖i.f x‖ ≤ D)
    (n : ℕ) (x : X) : ‖term a n x‖ ≤ D ^ a.length := by
  induction a with
  | nil => simp [term]
  | cons i a ih =>
    simp only [List.length_cons, pow_succ', term, List.map_cons, List.prod_cons, norm_mul]
    exact mul_le_mul (h i List.mem_cons_self _)
      (ih fun j hj => h j (List.mem_cons_of_mem i hj)) (norm_nonneg _) hD

theorem bound_A {D : ℝ} (hD : 0 ≤ D) (h : ∀ i ∈ a, ∀ x, ‖i.f x‖ ≤ D)
    (n : ℕ) (x : X) : ‖A a n x‖ ≤ D ^ a.length := by
  by_cases hn : n = 0
  · simp [A, hn, pow_nonneg hD]
  rw [A, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, D ^ a.length :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun _ _ => bound_term hD h _ _)) (by positivity)
    _ = _ := by simp [nsmul_eq_mul, hn]

theorem meas_Q (hJ : ∀ T ∈ J, MeasurePreserving T μ μ) (ms : List ℕ) {f : X → ℝ}
    (hf : Measurable f) : Measurable (Q J ms f) := by
  induction J generalizing ms with
  | nil => exact hf
  | cons T J ih =>
    cases ms with
    | nil => exact hf
    | cons M ms =>
      exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
        (ih (fun U h => hJ U (List.mem_cons_of_mem _ h)) ms).comp
          ((hJ T List.mem_cons_self).measurable.iterate (i+1)))

theorem tendsto_Q (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    {f : ℕ → X → ℝ} {g : X → ℝ} (h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (ms : List ℕ) : ∀ᵐ x ∂μ, Tendsto (fun n => Q J ms (f n) x) atTop (𝓝 (Q J ms g x)) := by
  induction J generalizing ms with
  | nil => exact h
  | cons T J ih =>
    cases ms with
    | nil => exact h
    | cons M ms =>
      have ht := ih (fun U hU => hJ U (List.mem_cons_of_mem _ hU)) ms
      have ha : ∀ᵐ x ∂μ, ∀ i : ℕ, Tendsto (fun n => Q J ms (f n) (T^[i+1] x)) atTop
          (𝓝 (Q J ms g (T^[i+1] x))) :=
        ae_all_iff.2 fun i => ((hJ T List.mem_cons_self).iterate (i+1)).quasiMeasurePreserving.ae ht
      filter_upwards [ha] with x hx
      exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => hx i)

end Means
end Spatial
