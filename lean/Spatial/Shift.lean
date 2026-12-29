-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.ShiftDefs

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
namespace Spatial
variable {d : ℕ}

/-- At any lattice site the positive iterates along a coordinate axis are
independent samples from the marginal. Use the L¹ strong law, which includes
the uniform integrability argument, so no second moment is required. -/
theorem sharp_avg_L1 (hd : 2 ≤ d) (j : Fin d) (v : Fin d → ℤ) :
    Tendsto (fun N => eLpNorm (fun x =>
      avg (sharpShift j) N (fun y => y v) x - sharpMean d) 1 (sharpMeasure d))
      atTop (𝓝 0) := by
  let site : ℕ → Fin d → ℤ := fun n => v + Pi.single j ((n + 1 : ℕ) : ℤ)
  have hi : Function.Injective site := by
    intro a b h
    have h' := congrFun (add_left_cancel (show v + _ = v + _ from h)) j
    simpa using h'
  let X : ℕ → SharpSpace d → ℝ := fun n x => x (site n)
  have hind : iIndepFun X (sharpMeasure d) := (sharp_independent d).precomp hi
  have hid (n : ℕ) : IdentDistrib (X n) (X 0) (sharpMeasure d) (sharpMeasure d) :=
    (sharp_eval (site n)).hasLaw.identDistrib (sharp_eval (site 0)).hasLaw
  have hint : MemLp (X 0) 1 (sharpMeasure d) :=
    memLp_one_iff_integrable.mpr (sharp_integrable hd (site 0))
  have ht := strong_law_Lp le_rfl ENNReal.one_ne_top X hint
    (fun _ _ h => hind.indepFun h) hid
  simpa only [X, site, smul_eq_mul, sharp_integral_eq, avg, sharpShift_iterate,
    sharpMean] using ht

theorem sharpMean_nonneg (d : ℕ) : 0 ≤ sharpMean d := by
  rw [sharpMean, ← sharp_integral_eq (0 : Fin d → ℤ)]
  exact integral_nonneg_of_ae ((sharp_nonneg d).mono fun _ h => h 0)

variable [NeZero d]

theorem sharpJ_length (d : ℕ) [NeZero d] (inside : Bool) :
    (sharpJ d inside).length = if inside then d else d - 1 := by
  have := NeZero.ne d
  cases inside <;> simp [sharpJ, sharpTail]
  omega

theorem sharpRest_length (d : ℕ) [NeZero d] (inside : Bool) (r : ℕ)
    (hr : inside = false → 1 ≤ r) : (sharpRest d inside r).length = r := by
  cases inside with
  | false => simpa [sharpRest] using Nat.sub_add_cancel (hr rfl)
  | true => simp [sharpRest]

private theorem sharp_ne_main_of_one {l : Slot (SharpSpace d)} (h : l.f = fun _ => 1) :
    l ≠ sharpMain d := by
  rintro rfl
  simpa [sharpMain] using congrFun h 0

theorem sharpMain_mem_J (d : ℕ) [NeZero d] (inside : Bool) :
    sharpMain d ∈ sharpJ d inside ↔ inside = true := by
  have h : sharpMain d ∉ sharpTail d := by
    intro hm
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
    exact sharp_ne_main_of_one (l := sharpOne j) rfl hj
  cases inside <;> simp [sharpJ, h]

theorem sharpMain_mem_rest (d : ℕ) [NeZero d] (inside : Bool) (r : ℕ) :
    sharpMain d ∈ sharpRest d inside r ↔ inside = false := by
  have h : sharpMain d ≠ sharpId d := (sharp_ne_main_of_one rfl).symm
  cases inside <;> simp [sharpRest, List.mem_replicate, h]

/-- Pulling the main slot to the front leaves only slots with input one. -/
theorem sharpSlots_perm (d : ℕ) [NeZero d] (inside : Bool) (r : ℕ) :
    (sharpSlots d inside r).Perm
      (sharpMain d :: (sharpTail d ++ List.replicate (if inside then r else r - 1)
        (sharpId d))) := by
  cases inside
  · exact List.perm_middle
  · exact List.Perm.refl _

theorem sharp_slot_cases {inside : Bool} {r : ℕ} {l : Slot (SharpSpace d)}
    (hl : l ∈ sharpSlots d inside r) :
    l = sharpMain d ∨ (∃ j : Fin d, l = sharpOne j) ∨ l = sharpId d := by
  rcases List.mem_cons.mp ((sharpSlots_perm d inside r).mem_iff.mp hl) with h | h
  · exact Or.inl h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact Or.inr (Or.inl ⟨j, rfl⟩)
  · exact Or.inr (Or.inr (List.mem_replicate.mp h).2)

theorem sharp_others_one {inside : Bool} {r : ℕ} {l : Slot (SharpSpace d)}
    (hl : l ∈ sharpSlots d inside r) (hne : l ≠ sharpMain d) : l.f = fun _ => 1 := by
  rcases sharp_slot_cases hl with h | ⟨j, rfl⟩ | rfl
  · exact (hne h).elim
  · rfl
  · rfl

theorem sharpMain_integrable (hd : 2 ≤ d) :
    Integrable (sharpMain d).f (sharpMeasure d) :=
  (sharp_integrable hd 0).ofReal

theorem sharpMain_moment_iff (hd : 2 ≤ d) (α : ℝ) :
    Integrable (fun x => ‖(sharpMain d).f x‖ *
      (1 + Real.posLog ‖(sharpMain d).f x‖) ^ α) (sharpMeasure d) ↔ α < (d : ℝ) - 1 :=
  sharp_complex_moment_iff hd 0 α

theorem sharpLimit_eq_integral (x : SharpSpace d) :
    sharpLimit d x = ∫ y, (sharpMain d).f y ∂sharpMeasure d := by
  simp only [sharpLimit, sharpMain, integral_complex_ofReal, sharp_integral_eq, sharpMean]

theorem sharp_system (d : ℕ) [NeZero d] (inside : Bool) (r : ℕ) :
    System (sharpMeasure d) (sharpSlots d inside r) := by
  constructor
  · intro l hl
    rcases sharp_slot_cases hl with rfl | ⟨j, rfl⟩ | rfl
    · exact ⟨sharpShift_preserving 0, by unfold sharpMain; fun_prop⟩
    · exact ⟨sharpShift_preserving j, measurable_const⟩
    · exact ⟨MeasurePreserving.id _, measurable_const⟩
  · intro l hl m hm
    rcases sharp_slot_cases hl with rfl | ⟨j, rfl⟩ | rfl <;>
      rcases sharp_slot_cases hm with rfl | ⟨k, rfl⟩ | rfl <;>
      first | exact sharpShift_commute _ _ | exact fun _ => rfl

theorem sharp_normLimit (hd : 2 ≤ d) (inside : Bool) (r : ℕ) :
    NormLimit (sharpMeasure d) 1 (sharpSlots d inside r) (sharpLimit d) := by
  refine ⟨measurable_const, memLp_const _, ?_⟩
  refine (sharp_avg_L1 hd (0 : Fin d) 0).congr' (Eventually.of_forall fun N => ?_)
  simp_rw [sharp_A, sharpLimit, ← Complex.ofReal_sub]
  have hm : Measurable (fun x =>
      avg (sharpShift (0 : Fin d)) N (fun y => y 0) x - sharpMean d) := by
    simp only [avg, sharpShift_iterate]
    fun_prop
  exact eLpNorm_congr_norm_ae hm.aestronglyMeasurable
    (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    (Eventually.of_forall fun x => (Complex.norm_real _).symm)

end Spatial
