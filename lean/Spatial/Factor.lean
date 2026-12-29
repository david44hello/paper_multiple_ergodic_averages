-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Step
public import Spatial.Birkhoff
public import Spatial.Transfer
public import Spatial.Disintegrate
public import Spatial.Lifting
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

universe u
variable {X : Type u} {Z : MeasurableSpace X} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {s r : ℕ}

theorem DualLift.cauchy (ih : Stage.{u} s (r+1))
    {J : List (X → X)} {a : List (Slot X)}
    (hj : J.length = s+1) (hl : DualLift μ J a r) :
    SpatialCauchy μ J (A a) := by
  obtain ⟨Y, mY, ysb, ν, pν, b, c, κ, hκ, K, hlen, hr, hb, hbd, ⟨hd⟩, hK, hKb, ht⟩ := hl
  have hsub : b ⊆ b ++ c := fun _ hi => List.mem_append_left _ hi
  have hV := Means.mp (Means.subsys hb hsub)
  exact spatialCauchy_transfer hb hbd hd.fibres hV hK hKb ht
    (ih.extra (scalarBirkhoff ν) b c (hlen.trans hj) hr hb hbd)

/-- The factor step, first for a dual function, then for the finite
span and finally for its closure in the square-integral norm. -/
theorem DualDensity.cauchy [StandardBorelSpace X] (ih : Stage.{u} s (r+1))
    {i : Slot X} {j a : List (Slot X)} (hj : j.length = s+1) (ha : a.length = r)
    (hs : System μ (i :: (j ++ a))) (hb : ∀ l ∈ j ++ a, RealUnit l.f)
    (hz : Z ≤ mX) (hd : DualDensity μ i (j ++ a) Z)
    {g : X → ℂ} (hgm : Measurable[Z] g) (hg : RealUnit g) :
    g ∈ goodSlot μ (dirs j) i.T (j ++ a) := by
  have hsub : j ⊆ i :: (j ++ a) := fun _ h =>
    List.mem_cons_of_mem i (List.mem_append_left _ h)
  have hbg : Bdd (⟨i.T,g⟩ :: (j ++ a)) := by
    refine ⟨1,fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hg.1
    · exact (hb l hl).1
  apply goodSlot_iff.mpr
  apply spatialCauchy_cons_of_approx_eLpNorm (i := ⟨i.T,g⟩) (others := j ++ a) (scalarBirkhoff μ)
    (Means.mp (Means.subsys hs hsub)) (hs.1 i List.mem_cons_self).1
    (hgm.mono hz le_rfl) hbg (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  intro ε hε
  obtain ⟨ν, pν, κ, hκ, hcube, hden⟩ := hd
  obtain ⟨f, hfm, hfb, hclose, hspan⟩ := hden g hgm hg ε hε
  refine ⟨f,hfm,hfb,hclose,goodSlot_iff.mp ?_⟩
  refine (Submodule.span_le (p := goodSlot μ (dirs j) i.T (j ++ a))).mpr ?_ hspan
  intro h hl
  apply goodSlot_iff.mpr
  subst r
  apply DualLift.cauchy ih (by simp [dirs,hj])
  exact root_to_lift hs ⟨1, fun l h => (hb l h).1⟩ hcube hl
end Spatial
