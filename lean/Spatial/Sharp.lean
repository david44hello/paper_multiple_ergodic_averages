-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.SharpLaw
public import Spatial.SharpMoment

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
namespace Spatial

namespace Sharp

/-- Test a single large atom at each of the distinct translated sites. -/
def hit {d : ℕ} (D k : ℕ) (b : Block d) : Set (SharpSpace d) :=
  (fun x => x (latticeSite D b)) ⁻¹' {(2 : ℝ) ^ ((∑ i, b.1 i) + k + 1)}

theorem measurable_hit {d : ℕ} (D k : ℕ) (b : Block d) : MeasurableSet (hit D k b) :=
  (sharp_eval _).measurable (measurableSet_singleton _)

theorem independent_hit (d D k : ℕ) :
    iIndepSet (hit (d := d) D k) (sharpMeasure d) := by
  apply (iIndepSet_iff_meas_biInter (measurable_hit D k)).mpr
  intro s
  have hi := (sharp_independent d).precomp (latticeSite_injective (d := d) D)
  exact hi.measure_inter_preimage_eq_mul s
    (sets := fun b => {(2 : ℝ) ^ ((∑ i, b.1 i) + k + 1)})
    (fun _ _ => measurableSet_singleton _)

theorem hit_mass_top {d : ℕ} (hd : 0 < d) (D k : ℕ) :
    (∑' b : Block d, sharpMeasure d (hit D k b)) = ∞ := by
  refine Eq.trans (tsum_congr fun b => ?_) (block_mass_top hd k (normalizer_pos d))
  unfold hit
  rw [(sharp_eval _).measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    sharpLaw_atom]

/-- Apply the second Borel-Cantelli lemma after enumerating the sites. -/
theorem ae_hit {d : ℕ} (hd : 0 < d) (D k : ℕ) :
    ∀ᵐ x ∂sharpMeasure d, ∃ b : Block d, x ∈ hit D k b := by
  let : Infinite (Block d) := Infinite.of_injective
    (fun n : ℕ => (⟨fun _ => n, fun _ => ⟨0, by positivity⟩⟩ : Block d)) (by
      intro n m h
      exact congrArg (fun b : Block d => b.1 ⟨0, hd⟩) h)
  let e := Classical.choice (inferInstance : Nonempty (ℕ ≃ Block d))
  let s := hit D k ∘ e
  have hm : ∀ n, MeasurableSet (s n) := fun n => measurable_hit D k (e n)
  have hi : iIndepSet s (sharpMeasure d) := (independent_hit d D k).precomp e.injective
  have hs : (∑' n, sharpMeasure d (s n)) = ∞ :=
    (e.tsum_eq (fun b => sharpMeasure d (hit D k b))).trans (hit_mass_top hd D k)
  have hlim : ∀ᵐ x ∂sharpMeasure d, x ∈ limsup s atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).mpr
      (measure_limsup_eq_one hm hi hs)
  filter_upwards [hlim] with x hx
  obtain ⟨n, hn⟩ := (mem_limsup_iff_frequently_mem.mp hx).exists
  exact ⟨e n, hn⟩

theorem ae_large_nat {d : ℕ} (hd : 0 < d) (B D : ℕ) :
    ∀ᵐ x ∂sharpMeasure d, ∃ v : Fin d → ℕ,
      (∀ i, D ≤ v i) ∧ (B : ℝ) * (∏ i, (v i : ℝ)) < x (fun i => (v i : ℤ)) := by
  obtain ⟨k, hk⟩ := site_bound d B D
  filter_upwards [ae_hit hd D k] with x hx
  obtain ⟨b, hb⟩ := hx
  refine ⟨site D b, site_ge D b, ?_⟩
  have he : x (latticeSite D b) = 2 ^ ((∑ i, b.1 i) + k + 1) := hb
  exact (hk b).trans_eq he.symm

end Sharp

/-- Simultaneous large sites for every threshold and every lower bound
on the coordinates. Only countably many thresholds enter the null set. -/
theorem sharp_large {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ x ∂sharpMeasure d, ∀ B : ℝ, ∀ D : ℕ, ∃ v : Fin d → ℕ,
      (∀ i, D ≤ v i) ∧ B * (∏ i, (v i : ℝ)) < x (fun i => (v i : ℤ)) := by
  have h := ae_all_iff.mpr fun B => ae_all_iff.mpr fun D =>
    Sharp.ae_large_nat (d := d) (by omega) B D
  filter_upwards [h] with x hx B D
  obtain ⟨n, hn⟩ := exists_nat_gt B
  obtain ⟨v, hv, hl⟩ := hx n D
  exact ⟨v, hv, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hn.le (by positivity)) hl⟩

/-- For each pair of thresholds the set of witnesses is infinite, since
the simultaneous conclusion allows the minimum side to be increased. -/
theorem sharp_large_infinite {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ x ∂sharpMeasure d, ∀ B : ℝ, ∀ D : ℕ,
      {v : Fin d → ℕ | (∀ i, D ≤ v i) ∧
        B * (∏ i, (v i : ℝ)) < x (fun i => (v i : ℤ))}.Infinite := by
  filter_upwards [sharp_large hd] with x hx B D
  intro hfin
  obtain ⟨w, hw⟩ := hfin.bddAbove
  let j : Fin d := ⟨0, by omega⟩
  obtain ⟨v, hv, hl⟩ := hx B (max D (w j + 1))
  have hvw : v ≤ w := hw (show v ∈ _ from
    ⟨fun i => (le_max_left _ _).trans (hv i), hl⟩)
  exact (Nat.not_succ_le_self _) ((le_max_right _ _).trans ((hv j).trans (hvw j)))

end Spatial
