-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Centered
public import Spatial.Factor
public import Spatial.Coding
public import Spatial.Split
public import Spatial.Padding
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial

universe u
variable {X : Type u} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {s r : ℕ}

theorem Stage.real_step (ih : Stage.{u} s (r+1)) (cube : CubeInputs.{u})
    (hr : 0 < r) (j i : Slot X) (js a : List (Slot X)) (hjs : js.length = s)
    (ha : a.length = r) (hs : System μ (i :: j :: (js ++ a)))
    (hu : ∀ l ∈ i :: j :: (js ++ a), RealUnit l.f) :
    i.f ∈ goodSlot μ (dirs (j :: js)) i.T ((j :: js) ++ a) := by
  obtain ⟨B,H,hfactor⟩ := cube μ
  obtain ⟨Z,hz,hd⟩ := hfactor i (j :: (js ++ a)) (by simp [ha]; omega) hs hu
  let : MeasurableSpace X := mX
  obtain ⟨g,c,hgm,hg,hcm,hc,hce,heq⟩ := split_real_slot (μ := μ) hz.1
    (hs.1 i List.mem_cons_self).2 (hu i List.mem_cons_self)
  have hother : ∀ l ∈ (j :: js) ++ a, RealUnit l.f :=
    fun l hl => hu l (List.mem_cons_of_mem i hl)
  have hproj := DualDensity.cauchy (j := j :: js) (a := a) ih (by simp [hjs]) ha hs hother hz.1 hd hgm hg
  let k : Slot X := ⟨i.T,c⟩
  have hk : System μ (j :: k :: (js ++ a)) :=
    system_perm (List.Perm.swap j k _) (system_change hs hcm)
  have huk : ∀ l ∈ j :: k :: (js ++ a), RealUnit l.f := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hother _ List.mem_cons_self
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hc
    exact hother _ (List.mem_cons_of_mem _ hl)
  have hzero : B (boxDirs k (j :: (js ++ a))) k.f = 0 := hz.2 c hcm hc hce
  have hcent := ih.centered H hjs ha hk huk hzero
  let V := goodSlot μ (dirs (j :: js)) i.T ((j :: js) ++ a)
  exact heq.symm ▸ (V.add_mem hproj (V.smul_mem (2 : ℂ) hcent) : g + (2 : ℂ) • c ∈ V)

theorem Stage.next (ih : Stage.{u} s (r+1)) (cube : CubeInputs.{u})
    (hr : 0 < r) : Stage.{u} (s+1) (r+1) := by
  apply stage_of_stageSB
  intro Y _ _ ν _
  apply reduce_to_real
  intro J b hJ hb hs hu
  cases J with
  | nil => simp at hJ
  | cons j js =>
    cases b with
    | nil => simp at hb
    | cons i a =>
      have hperm : ((j :: js) ++ (i :: a)).Perm (i :: j :: (js ++ a)) :=
        (List.Perm.cons j List.perm_middle).trans (List.Perm.swap i j _)
      rw [perm_A hperm]
      exact goodSlot_iff.mp (ih.real_step cube hr j i js a
        (Nat.succ.inj hJ) (Nat.succ.inj hb) (system_perm hperm hs)
        (fun l hl => hu l (hperm.mem_iff.mpr hl)))

theorem all_stages (cube : CubeInputs.{u}) (hr : 2 ≤ r)
    (hp : Pointwise.{u} r) (s : ℕ) : Stage.{u} s r := by
  cases r with
  | zero => omega
  | succ r =>
    induction s with
    | zero => exact stage_zero hp
    | succ s ih => exact ih.next cube (by omega)

theorem equivalence (cube : CubeInputs.{u}) (hr : 2 ≤ r) (s : ℕ) :
    Pointwise.{u} r ↔ Rect.{u} s r :=
  ⟨fun hp => rect_of_stage (all_stages cube hr hp s), pointwise_of_rect⟩

end Spatial
