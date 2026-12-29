-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Assertions
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

universe u
variable {X : Type u} [MeasurableSpace X] {μ : Measure X}

def neutralSlot (X : Type u) [MeasurableSpace X] : Slot X :=
  ⟨MeasurableEquiv.refl X, fun _ => 1⟩

theorem pad_system {a : List (Slot X)} (hs : System μ a) (s : ℕ) :
    System μ (List.replicate s (neutralSlot X) ++ a) := by
  constructor
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain rfl := (List.mem_replicate.mp hi).2
      exact ⟨MeasurePreserving.id μ, measurable_const⟩
    · exact hs.1 i hi
  · intro i hi j hj
    rcases List.mem_append.mp hi with hi | hi
    · obtain rfl := (List.mem_replicate.mp hi).2
      exact fun _ => rfl
    rcases List.mem_append.mp hj with hj | hj
    · obtain rfl := (List.mem_replicate.mp hj).2
      exact fun _ => rfl
    · exact hs.2 i hi j hj

theorem pad_bound {a : List (Slot X)} (hb : Bdd a) (s : ℕ) :
    Bdd (List.replicate s (neutralSlot X) ++ a) := by
  obtain ⟨D,hD⟩ := hb
  refine ⟨max 1 D, fun i hi x => ?_⟩
  rcases List.mem_append.mp hi with hi | hi
  · obtain rfl := (List.mem_replicate.mp hi).2
    simp [neutralSlot]
  · exact le_max_of_le_right (hD i hi x)

theorem pad_A (a : List (Slot X)) (s : ℕ) :
    A (List.replicate s (neutralSlot X) ++ a) = A a := by
  funext n x
  simp [A, term, List.map_replicate, List.prod_replicate, neutralSlot]

theorem pad_Q (s N : ℕ) (hN : N ≠ 0) (f : X → ℝ) :
    Q (dirs (List.replicate s (neutralSlot X))) (List.replicate s N) f = f := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.replicate_succ, List.replicate_succ]
    change avg id N (Q (dirs (List.replicate s (neutralSlot X))) (List.replicate s N) f) = f
    rw [ih]
    funext x
    simp [avg, nsmul_eq_mul, hN]

theorem error_one (a : List (Slot X)) (L : X → ℂ) (N : ℕ) (x : X) :
    bandDeviation a L 1 N x = ‖A a N x - L x‖ := by
  simp [bandDeviation, bandMax, band, Nat.floor_natCast]

/-- Inserting s identity maps removes the spatial means, at any fixed s. -/
theorem pointwise_of_rect {s r : ℕ} (h : Rect.{u} s r) : Pointwise.{u} r := by
  intro X _ μ _ a ha hs hb
  obtain ⟨L, _, hL⟩ := h μ (List.replicate s (neutralSlot X)) a (List.length_replicate ..)
    ha (pad_system hs s) (pad_bound hb s)
  filter_upwards [hL 1 le_rfl] with x hx
  refine ⟨L x, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨R,hR⟩ := hx ε hε
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop 0] with n hn hn'
  have hms : Sides (dirs (List.replicate s (neutralSlot X))).length R
      (List.replicate s n) := by
    refine ⟨by simp [dirs], fun m hm => ?_⟩
    rwa [(List.mem_replicate.mp hm).2]
  have hw := hR n hn _ hms
  dsimp only at hw
  rw [pad_Q _ _ hn'.ne', error_one, pad_A, abs_of_nonneg (norm_nonneg _)] at hw
  rwa [dist_eq_norm]

theorem stage_zero {r : ℕ} (h : Pointwise.{u} r) : Stage.{u} 0 r := by
  intro X _ μ _ j a hj ha hs hb
  obtain rfl := List.eq_nil_of_length_eq_zero hj
  filter_upwards [h μ a ha hs hb] with x hx
  obtain ⟨l,hl⟩ := hx
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hl (ε/2) (half_pos hε))
  refine ⟨R, fun n hn m hm ms _ => ?_⟩
  change ‖A a n x - A a m x‖ < ε
  rw [← dist_eq_norm]
  exact lt_of_le_of_lt (dist_triangle_right _ _ l)
    ((add_lt_add (hR n hn) (hR m hm)).trans_eq (add_halves ε))

end Spatial
