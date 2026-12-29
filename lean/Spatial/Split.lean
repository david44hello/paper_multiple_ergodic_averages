-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Spatial.RealReduction
public import Spatial.Center
public import Spatial.Defs.Lift
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

variable {X : Type*} {Z : MeasurableSpace X} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- Choose a bounded everywhere representative on the factor. -/
private theorem clipped_projection (hz : Z ≤ mX) {a : X → ℝ}
    (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) :
    ∃ g : X → ℝ, Measurable[Z] g ∧ (∀ x, |g x| ≤ 1) ∧ g =ᵐ[μ] μ[a | Z] := by
  have hia : Integrable a μ :=
    (integrable_const (1 : ℝ)).mono' ha.aestronglyMeasurable (Eventually.of_forall hb)
  have h1 : μ[a | Z] ≤ᵐ[μ] μ[fun _ => (1 : ℝ) | Z] :=
    condExp_mono hia (integrable_const _) (Eventually.of_forall fun x => (abs_le.mp (hb x)).2)
  have h2 : μ[fun _ => (-1 : ℝ) | Z] ≤ᵐ[μ] μ[a | Z] :=
    condExp_mono (integrable_const _) hia (Eventually.of_forall fun x => (abs_le.mp (hb x)).1)
  rw [condExp_const hz] at h1 h2
  let g := μ[a | Z]
  have hm : Measurable[Z] g := stronglyMeasurable_condExp.measurable
  refine ⟨fun x => if |g x| ≤ 1 then g x else 0,
    ?_, ?_, ?_⟩
  · let : MeasurableSpace X := Z
    exact hm.ite (measurableSet_le hm.abs measurable_const) measurable_const
  · intro x
    dsimp only
    split
    · assumption
    · simp
  · filter_upwards [h2,h1] with x hx hy
    exact ite_eq_left (abs_le.mpr ⟨hx,hy⟩)

/-- For a real input in the unit ball, split into a factor function and
twice a centered function, both still in the unit ball. -/
theorem split_real_slot (hz : Z ≤ mX) {f : X → ℂ} (hm : Measurable f) (hr : RealUnit f) :
    ∃ g c : X → ℂ, Measurable[Z] g ∧ RealUnit g ∧ Measurable c ∧ RealUnit c ∧
      μ[fun x => (c x).re | Z] =ᵐ[μ] (fun _ => 0) ∧ f = g + (2 : ℂ) • c := by
  let a : X → ℝ := fun x => (f x).re
  have ha : Measurable a := hm.re
  have hb : ∀ x, |a x| ≤ 1 := fun x => (Complex.abs_re_le_norm _).trans (hr.1 x)
  obtain ⟨g,hg,hgb,heq⟩ := clipped_projection (μ := μ) hz ha hb
  let b : X → ℝ := (2⁻¹ : ℝ) • (a - g)
  have hgm : Measurable g := hg.mono hz le_rfl
  have hbm : Measurable b := measurable_const.mul (ha.sub hgm)
  have hia : Integrable a μ :=
    (integrable_const (1 : ℝ)).mono' ha.aestronglyMeasurable (Eventually.of_forall hb)
  have hig : Integrable g μ :=
    (integrable_const (1 : ℝ)).mono' hgm.aestronglyMeasurable (Eventually.of_forall hgb)
  have hc : μ[b | Z] =ᵐ[μ] (fun _ => 0) := by
    have hsub := condExp_sub hia hig Z
    rw [condExp_of_stronglyMeasurable hz hg.stronglyMeasurable hig] at hsub
    filter_upwards [condExp_smul (μ := μ) (2⁻¹ : ℝ) (a - g) Z, hsub, heq] with x hx hy hxg
    change μ[(2⁻¹ : ℝ) • (a - g) | Z] x = 0
    rw [hx, Pi.smul_apply, hy, Pi.sub_apply, hxg, sub_self, smul_zero]
  refine ⟨fun x => (g x : ℂ), fun x => (b x : ℂ),
    Complex.continuous_ofReal.measurable.comp hg,
    ⟨fun x => by simpa using hgb x, fun _ => rfl⟩,
    Complex.continuous_ofReal.measurable.comp hbm, ⟨?_, fun _ => rfl⟩, hc, ?_⟩
  · intro x
    rw [Complex.norm_real, Real.norm_eq_abs]
    change |(2 : ℝ)⁻¹ * (a x - g x)| ≤ 1
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
    linarith [abs_sub (a x) (g x), hb x, hgb x]
  · funext x
    apply Complex.ext
    · simp [b, a]
    · simp [hr.2]

end Spatial
