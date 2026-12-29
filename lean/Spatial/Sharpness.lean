-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Divergence
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

variable {d : ℕ} [NeZero d]

/-- A change of representative does not affect any of the countably many
finite spatial averages, simultaneously almost everywhere. -/
theorem sharp_all_limits (hd : 2 ≤ d) (inside : Bool) (r : ℕ) {L : SharpSpace d → ℂ}
    (hL : NormLimit (sharpMeasure d) 1 (sharpSlots d inside r) L) :
    ∀ᵐ x ∂sharpMeasure d,
      (∀ B : ℝ, ∀ D : ℕ, ∃ N ≥ D, ∃ ms,
        Sides (dirs (sharpJ d inside)).length D ms ∧
        B < Q (dirs (sharpJ d inside)) ms (bandDeviation (sharpSlots d inside r) L 1 N) x) ∧
      ¬ Joint (dirs (sharpJ d inside)).length (fun N ms =>
        Q (dirs (sharpJ d inside)) ms (bandDeviation (sharpSlots d inside r) L 1 N) x) := by
  let μ := sharpMeasure d
  let S := sharpSlots d inside r
  let J := dirs (sharpJ d inside)
  have hsub : sharpJ d inside ⊆ S := fun _ hi => List.mem_append_left _ hi
  have hJ := Means.mp (Means.subsys (sharp_system d inside r) hsub)
  have hlim := sharp_normLimit hd inside r
  have he : sharpLimit d =ᵐ[μ] L := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm (μ := μ) (f := A S) (g := sharpLimit d)
      one_ne_zero hlim.2.2)
    (tendstoInMeasure_of_tendsto_eLpNorm (μ := μ) (f := A S) (g := L) one_ne_zero hL.2.2)
  have hall : ∀ᵐ x ∂μ, ∀ N : ℕ, ∀ ms : List ℕ,
      Q J ms (bandDeviation S (sharpLimit d) 1 N) x = Q J ms (bandDeviation S L 1 N) x := by
    refine ae_all_iff.mpr fun N => ae_all_iff.mpr fun ms => ?_
    have ht : ∀ᵐ x ∂μ, Tendsto (fun _ : ℕ => bandDeviation S (sharpLimit d) 1 N x)
        atTop (𝓝 (bandDeviation S L 1 N x)) := by
      filter_upwards [he] with x hx
      simp only [bandDeviation,hx]
      exact tendsto_const_nhds
    filter_upwards [Means.tendsto_Q hJ (f := fun _ => bandDeviation S (sharpLimit d) 1 N) ht ms]
      with x hx
    exact tendsto_nhds_unique tendsto_const_nhds hx
  filter_upwards [sharp_divergence hd inside r, hall] with x hx hq
  have hbig : ∀ B : ℝ, ∀ D : ℕ, ∃ N ≥ D, ∃ ms, Sides J.length D ms ∧
      B < Q J ms (bandDeviation S L 1 N) x := by
    intro B D
    obtain ⟨N,hN,ms,hms,hlarge⟩ := hx B D
    exact ⟨N,hN,ms,hms,hlarge.trans_eq (hq N ms)⟩
  refine ⟨hbig, fun hconv => ?_⟩
  obtain ⟨R,hR⟩ := hconv 1 zero_lt_one
  obtain ⟨N,hN,ms,hms,hlarge⟩ := hbig 1 R
  exact (not_lt_of_ge (hlarge.trans_le (le_abs_self _)).le) (hR N hN ms hms)

end Spatial
