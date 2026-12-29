-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Decay
public import Spatial.Step
public import Spatial.Birkhoff
public import Spatial.Power
public import Spatial.Integrated
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

universe u
variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {B : List (X → X) → (X → ℂ) → ℝ} {i j : Slot X} {js a : List (Slot X)}
    {s r : ℕ}

/-- The diagonal is harmless. Every off-diagonal displacement has at most
twice the block length many representations. -/
theorem BoxEstimates.gram_vanish (H : BoxEstimates μ B) (hs : System μ (j :: i :: a))
    (hr : ∀ l ∈ j :: i :: a, RealUnit l.f) (hz : B (boxDirs i (j :: a)) i.f = 0)
    {G : ℕ → ℕ → X → ℂ} (hG : ∀ m n, NormLimit μ 2 (gram j (i :: a) m n) (G m n)) :
    Tendsto (fun M : ℕ => ((M : ℝ) ^ 2)⁻¹ *
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, ∫ x, ‖G (m+1) (n+1) x‖ ∂μ)
        atTop (𝓝 0) := by
  let b := fun n => B (boxDirs i a) (boxDiff (gramU j i) i.f n)
  have hb : ∀ n, 0 ≤ b n := fun _ => H.nonneg _ _
  have ht := H.recurrence i j a hs (hr i (by simp))
  rw [hz, zero_pow (by positivity : (2 ^ (a.length + 2) : ℕ) ≠ 0)] at ht
  have hmean := triangular_vanish b hb (firstMoment_vanish b hb (2 ^ (a.length + 1)) (by positivity) ht)
  refine squeeze_zero (fun M => ?_) (fun M => ?_) hmean
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
      Finset.sum_nonneg fun n _ => integral_nonneg fun _ => norm_nonneg _)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
    have h := H.gram_integral hs hr (m+1) (n+1) (hG _ _)
    simpa only [b, Nat.dist, Nat.add_sub_add_right] using h

private theorem unit_gram_limit {J : List (X → X)} (hs : System μ (j :: a))
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    (hc : ∀ m n, SpatialCauchy μ J (A (gram j a m n)))
    (hb : ∀ l ∈ j :: a, ∀ x, ‖l.f x‖ ≤ 1) (m n : ℕ) :
    ∃ G, NormLimit μ 2 (gram j a m n) G ∧ ∀ x, ‖G x‖ ≤ 1 := by
  have hu := gram_unit hb m n
  obtain ⟨L,hL⟩ := normLimit_of_spatialCauchy hJ (gram_system hs m n) ⟨1,hu⟩ (hc m n)
  have ha : ∀ N x, ‖A (gram j a m n) N x‖ ≤ 1 := by
    intro N x
    simpa only [one_pow] using Means.bound_A zero_le_one hu N x
  obtain ⟨G,hG,hg,_⟩ := bounded_limit zero_le_one ha hL
  exact ⟨G,hG,hg⟩

theorem Stage.centered (ih : Stage.{u} s (r+1))
    (H : BoxEstimates μ B) (hjs : js.length = s) (ha : a.length = r)
    (hs : System μ (j :: i :: (js ++ a)))
    (hr : ∀ l ∈ j :: i :: (js ++ a), RealUnit l.f)
    (hz : B (boxDirs i (j :: (js ++ a))) i.f = 0) :
    i.f ∈ goodSlot μ (dirs (j :: js)) i.T ((j :: js) ++ a) := by
  have hb : ∀ l ∈ j :: i :: (js ++ a), ∀ x, ‖l.f x‖ ≤ 1 := fun l hl => (hr l hl).1
  have hsub : js ⊆ j :: i :: (js ++ a) := fun _ h =>
    List.mem_cons_of_mem j (List.mem_cons_of_mem i (List.mem_append_left _ h))
  have hJ := Means.mp (Means.subsys hs hsub)
  have hc : ∀ T ∈ dirs js, Function.Commute j.T T := by
    intro T ht
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ht
    exact hs.2 j List.mem_cons_self l (hsub hl)
  choose G hG hgu using unit_gram_limit hs hJ (ih.gram_entry hjs ha hs hb) hb
  have hgm := fun m n => (hG m n).1
  have he := ae_joint_gram_cons (scalarBirkhoff μ) hs hb hJ hgm hgu
    (fun m n => (ih.gram_entry hjs ha hs hb m n).limit hJ (hG m n))
  have hv := H.gram_vanish hs hr hz hG
  have h0 := ae_joint_of_gram (scalarBirkhoff μ) hs hb hJ hc hgm hgu he hv
  apply goodSlot_iff.mpr
  change SpatialCauchy μ (dirs (j :: js)) (A (i :: j :: (js ++ a)))
  rw [perm_A (List.Perm.swap j i (js ++ a))]
  apply SpatialCauchy.of_joint (L := fun _ => 0)
  simpa only [sub_zero,dirs,List.map_cons] using h0

end Spatial
