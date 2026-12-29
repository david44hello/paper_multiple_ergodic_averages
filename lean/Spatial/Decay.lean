-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.RealReduction
public import Spatial.Center
public import Spatial.Defs.Lift
public import Spatial.Limit
public import Spatial.Triangular
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

open scoped ComplexConjugate
namespace BoxEstimates
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {B : List (X → X) → (X → ℂ) → ℝ} {i j : Slot X} {a : List (Slot X)}

private theorem gram_real {a : List (Slot X)} (j : Slot X)
    (h : ∀ l ∈ a, RealUnit l.f) (m n : ℕ) :
    ∀ l ∈ gram j a m n, RealUnit l.f := by
  intro k hk
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
  obtain ⟨hb,hr⟩ := h l hl
  constructor
  · intro x
    simp only [gramSlot, norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (by simpa using hb ((gramU j l)^[n] x))
  · intro x
    simp [gramSlot, Complex.mul_im, hr]

private theorem gram_translate (hr : RealUnit i.f) (j : Slot X) (m n : ℕ) :
    (gramSlot j m n i).f =
      fun x => boxDiff (gramU j i) i.f (Nat.dist m n) ((gramU j i)^[min m n] x) := by
  funext x
  have hc (y : X) := Complex.conj_eq_iff_im.mpr (hr.2 y)
  simp only [gramSlot, boxDiff, hc, ← Function.iterate_add_apply]
  rcases le_total m n with h | h
  · rw [min_eq_left h, Nat.dist_eq_sub_of_le h, Nat.sub_add_cancel h, mul_comm]
  · rw [min_eq_right h, Nat.dist_eq_sub_of_le_right h, Nat.sub_add_cancel h]

omit [IsProbabilityMeasure μ] in
theorem translate_gram (H : BoxEstimates μ B) (hs : System μ (j :: i :: a))
    (hr : RealUnit i.f) (m n : ℕ) :
    B (boxDirs (gramSlot j m n i) (gram j a m n)) (gramSlot j m n i).f =
      B (boxDirs i a) (boxDiff (gramU j i) i.f (Nat.dist m n)) := by
  have ht : Measurable (gramU j i) :=
    j.T.measurable.comp i.T.symm.measurable
  have hf := (hs.1 i (by simp)).2
  have hm : Measurable (boxDiff (gramU j i) i.f (Nat.dist m n)) :=
    (hf.comp (ht.iterate _)).mul (continuous_star.measurable.comp hf)
  have hu : RealUnit (boxDiff (gramU j i) i.f (Nat.dist m n)) := by
    constructor
    · intro x
      rw [boxDiff,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hr.1 _)).trans (by simpa using hr.1 x)
    · intro x
      simp [boxDiff,Complex.mul_im,hr.2]
  have hd : boxDirs (gramSlot j m n i) (gram j a m n) = boxDirs i a := by
    simp [boxDirs,gram,Function.comp_def,gramSlot,gramU]
  rw [hd,gram_translate hr]
  exact H.shift i j a hs _ hm hu _

theorem limit_integral (H : BoxEstimates μ B) (hs : System μ (i :: a))
    (hr : ∀ l ∈ i :: a, RealUnit l.f) {L : X → ℂ}
    (hL : NormLimit μ 2 (i :: a) L) :
    (∫ x, ‖L x‖ ∂μ) ≤ B (boxDirs i a) i.f := by
  obtain ⟨ns,hns,hsub⟩ := hL.subseq (by norm_num)
  apply le_of_forall_pos_le_add
  intro ε hε
  have h2 : eLpNorm L 2 μ ≤ ENNReal.ofReal (B (boxDirs i a) i.f + ε) :=
    Lp.eLpNorm_le_of_ae_tendsto (f := fun n => A (i :: a) (ns n))
      (hns.tendsto_atTop.eventually (H.norm i a hs hr ε hε))
      (fun n => (Means.meas_A hs _).aestronglyMeasurable)
      hL.1.aestronglyMeasurable hsub
  have h1 := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (f := L) (μ := μ)).trans h2
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (H.nonneg _ _) hε.le)).mp
  rw [integral_norm_eq_lintegral_eNorm hL.1.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hL.1.aestronglyMeasurable]
  exact ENNReal.ofReal_toReal_le.trans h1

theorem gram_integral (H : BoxEstimates μ B) (hs : System μ (j :: i :: a))
    (hr : ∀ l ∈ j :: i :: a, RealUnit l.f) (m n : ℕ) {L : X → ℂ}
    (hL : NormLimit μ 2 (gram j (i :: a) m n) L) :
    (∫ x, ‖L x‖ ∂μ) ≤ B (boxDirs i a) (boxDiff (gramU j i) i.f (Nat.dist m n)) := by
  rw [← H.translate_gram hs (hr i (by simp)) m n]
  exact H.limit_integral (i := gramSlot j m n i) (a := gram j a m n) (gram_system hs m n)
    (gram_real (a := i :: a) j (fun l hl => hr l (List.mem_cons_of_mem _ hl)) m n) hL

end BoxEstimates
end Spatial
