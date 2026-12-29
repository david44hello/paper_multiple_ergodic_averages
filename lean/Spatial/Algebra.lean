-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike
public import Spatial.Means
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {J : List (X → X)}
    {u v : ℕ → X → ℂ}

theorem SpatialCauchy.add (hu : SpatialCauchy μ J u) (hv : SpatialCauchy μ J v) :
    SpatialCauchy μ J (u + v) := by
  filter_upwards [hu,hv] with x hx hy
  intro ε hε
  obtain ⟨r,hr⟩ := hx (ε/2) (half_pos hε)
  obtain ⟨s,hs⟩ := hy (ε/2) (half_pos hε)
  refine ⟨max r s, fun n hn m hm ms hms => ?_⟩
  obtain ⟨hrn,hsn⟩ := max_le_iff.mp hn
  obtain ⟨hrm,hsm⟩ := max_le_iff.mp hm
  calc
    _ ≤ Q J ms (fun y => ‖u n y - u m y‖ + ‖v n y - v m y‖) x := by
      apply Means.mono
      intro y
      simp only [Pi.add_apply, add_sub_add_comm]
      exact norm_add_le _ _
    _ = _ := Means.add J ms _ _ x
    _ < ε := (add_lt_add (hr n hrn m hrm ms (Means.shrink hms (le_max_left ..)))
      (hs n hsn m hsm ms (Means.shrink hms (le_max_right ..)))).trans_eq (add_halves ε)

theorem SpatialCauchy.smul (hu : SpatialCauchy μ J u) (z : ℂ) :
    SpatialCauchy μ J (z • u) := by
  filter_upwards [hu] with x hx
  intro ε hε
  have hz : 0 < ‖z‖ + 1 := by positivity
  obtain ⟨r,hr⟩ := hx (ε/(‖z‖+1)) (div_pos hε hz)
  refine ⟨r, fun n hn m hm ms hms => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, Means.mul]
  have hpos := Means.pos J ms (f := fun y => ‖u n y - u m y‖) (fun _ => norm_nonneg _) x
  nlinarith [(lt_div_iff₀ hz).mp (hr n hn m hm ms hms)]

def cauchySpace (μ : Measure X) (J : List (X → X)) : Submodule ℂ (ℕ → X → ℂ) where
  carrier := {u | SpatialCauchy μ J u}
  zero_mem' := by
    change SpatialCauchy μ J 0
    refine Eventually.of_forall fun x ε hε => ?_
    exact ⟨0, fun _ _ _ _ ms _ => by simpa [Means.zero] using hε⟩
  add_mem' := fun hu hv => SpatialCauchy.add hu hv
  smul_mem' := fun z _ hu => SpatialCauchy.smul hu z

/-- The map in one slot with all other inputs fixed. -/
def single (T : X ≃ᵐ X) (a : List (Slot X)) : (X → ℂ) →ₗ[ℂ] (ℕ → X → ℂ) where
  toFun f := A (⟨T, f⟩ :: a)
  map_add' f g := by
    funext n x
    simp [A, term, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' z f := by
    funext n x
    simp only [A, term, List.map_cons, List.prod_cons, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm]

def goodSlot (μ : Measure X) (J : List (X → X)) (T : X ≃ᵐ X)
    (a : List (Slot X)) : Submodule ℂ (X → ℂ) :=
  (cauchySpace μ J).comap (single T a)

theorem goodSlot_iff {T : X ≃ᵐ X} {a : List (Slot X)} {f : X → ℂ} :
    f ∈ goodSlot μ J T a ↔ SpatialCauchy μ J (A (⟨T,f⟩ :: a)) := Iff.rfl

theorem perm_A {a b : List (Slot X)} (h : a.Perm b) : A a = A b := by
  funext N x
  rw [A,A]
  congr 1
  exact Finset.sum_congr rfl fun n _ => (h.map (fun i : Slot X => i.f (i.T^[n+1] x))).prod_eq

theorem mem_of_real_unit (V : Submodule ℂ (X → ℂ)) (f : X → ℂ) (hf : Measurable f)
    {D : ℝ} (hd : ∀ x, ‖f x‖ ≤ D) (h : ∀ g : X → ℂ, Measurable g → RealUnit g → g ∈ V) :
    f ∈ V := by
  let B := max 1 D
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  have aux (g : X → ℝ) (hm : Measurable g) (hg : ∀ x, |g x| ≤ D) :
      (fun x => (g x : ℂ)) ∈ V := by
    have hh : (fun x => ((g x / B : ℝ) : ℂ)) ∈ V := by
      refine h _ (Complex.continuous_ofReal.measurable.comp (hm.div_const B)) ⟨fun x => ?_, fun x => by simp⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hB, div_le_one hB]
      exact (hg x).trans (le_max_right ..)
    convert V.smul_mem (B : ℂ) hh using 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_div]
    field_simp
  have hr := aux (fun x => (f x).re) hf.re (fun x => (Complex.abs_re_le_norm _).trans (hd x))
  have hi := aux (fun x => (f x).im) hf.im (fun x => (Complex.abs_im_le_norm _).trans (hd x))
  convert V.add_mem hr (V.smul_mem Complex.I hi) using 1
  funext x
  simp [mul_comm Complex.I]

end Spatial
