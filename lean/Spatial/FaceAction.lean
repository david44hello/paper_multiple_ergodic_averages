-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.Defs.Lift
public import Spatial.Means

/-!
The cube maps and inputs from Paik and Shmalo, §10.1, (17)–(18).
Each nonroot vertex contributes to the slot indexed by one of its true bits.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
namespace Spatial

universe u
variable {X : Type u} [MeasurableSpace X]
variable {μ : Measure X} {i : Slot X} {b : List (Slot X)}
  {ν : Measure (Corners b.length X)} {κ : Kernel X (Corners b.length X)}
  {h : Nonroot b.length → X → ℂ}

/-- The slot supplying the transformation at vertex `e` of the `l`-th lift. -/
def faceActionAt (i : Slot X) (b : List (Slot X)) (l : Fin b.length)
    (e : Vertex b.length) : Slot X :=
  if e l then i else b.get l

/-- The pair of the cube map and the input for index `l`. -/
def faceActionSlot (i : Slot X) (b : List (Slot X)) (h : Nonroot b.length → X → ℂ)
    (l : Fin b.length) : Slot (Corners b.length X) where
  T := MeasurableEquiv.piCongrRight fun e => (faceActionAt i b l e).T
  f z := (b.get l).f (root z) * ∏ e : Nonroot b.length with e.property.choose = l, h e (z e.val)

/-- Lift each occurrence in the list to a measurable cube automorphism and its input. -/
def lifted (i : Slot X) (b : List (Slot X)) (h : Nonroot b.length → X → ℂ) :
    List (Slot (Corners b.length X)) :=
  List.ofFn (faceActionSlot i b h)

@[simp] theorem lifted_length (i : Slot X) (b : List (Slot X)) (h : Nonroot b.length → X → ℂ) :
    (lifted i b h).length = b.length :=
  List.length_ofFn

private theorem faceActionAt_mem (i : Slot X) (b : List (Slot X)) (l : Fin b.length)
    (e : Vertex b.length) : faceActionAt i b l e ∈ i :: b := by
  unfold faceActionAt
  split
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (b.get_mem l)

private theorem faceAction_preserving (hd : RatioCube μ i b ν κ)
    (h : Nonroot b.length → X → ℂ) (l : Fin b.length) :
    MeasurePreserving (faceActionSlot i b h l).T ν ν := by
  have heq : ⇑(faceActionSlot i b h l).T =
      faceMap ((b.get l).T ∘ i.T.symm) l ∘ diagMap i.T := by
    funext z e
    change (faceActionAt i b l e).T (z e) = _
    cases he : e l <;> simp [faceActionAt, faceMap, diagMap, he]
  rw [heq]
  exact (hd.side l).comp hd.diag

theorem lifted_system (hs : System μ (i :: b)) (hd : RatioCube μ i b ν κ)
    (hm : ∀ e, Measurable (h e)) : System ν (lifted i b h) := by
  constructor
  · intro j hj
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hj
    refine ⟨faceAction_preserving hd h l, ?_⟩
    have hf := (hs.1 _ (List.mem_cons_of_mem i (b.get_mem l))).2
    exact (hf.comp (measurable_pi_apply (fun _ : Fin b.length => false))).mul
      (Finset.measurable_fun_prod _ fun e _ => (hm e).comp (measurable_pi_apply e.val))
  · intro j hj k hk
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hj
    obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hk
    intro z
    funext e
    exact hs.2 _ (faceActionAt_mem i b l e) _ (faceActionAt_mem i b m e) (z e)

theorem lifted_bdd (i : Slot X) (hb : Bdd b) (hh : ∃ D : ℝ, ∀ e x, ‖h e x‖ ≤ D) :
    Bdd (lifted i b h) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨D, hD⟩ := hh
  refine ⟨B * max 1 D ^ Fintype.card (Nonroot b.length), ?_⟩
  intro j hj z
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hj
  have hf := hB _ (b.get_mem l) (root z)
  simp only [faceActionSlot, norm_mul]
  refine mul_le_mul hf ?_ (norm_nonneg _) ((norm_nonneg _).trans hf)
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun e _ => (hD e (z e.val)).trans (le_max_right 1 D))).trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ (le_max_left _ _) (Finset.card_le_univ _)

/-- The lifted directions project to the original directions in list order. -/
def liftedRootData (hs : System μ (i :: b)) (hd : RatioCube μ i b ν κ)
    (h : Nonroot b.length → X → ℂ) : RootData μ ν (dirs b) (dirs (lifted i b h)) κ where
  π := root
  hπ := measurable_pi_apply _
  joint := hd.joint
  directions := by
    unfold dirs lifted
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_of_length_eq_of_get List.length_ofFn.symm ?_
    intro j hj hj'
    rw [List.get_ofFn]
    let l : Fin b.length := ⟨j, hj⟩
    exact ⟨(hs.1 _ (List.mem_cons_of_mem i (b.get_mem l))).1,
      faceAction_preserving hd h l, ⟨(b.get l).T, rfl⟩, rfl⟩

theorem lifted_rootData (hs : System μ (i :: b)) (hd : RatioCube μ i b ν κ)
    (h : Nonroot b.length → X → ℂ) :
    Nonempty (RootData μ ν (dirs b) (dirs (lifted i b h)) κ) :=
  ⟨liftedRootData hs hd h⟩

-- On the root we see the original iterate. On each assigned vertex we see
-- the same iterate as on the diagonal cube, even at time zero.
private theorem faceAction_factor (i : Slot X) (b : List (Slot X))
    (h : Nonroot b.length → X → ℂ) (n : ℕ) (z : Corners b.length X) (l : Fin b.length) :
    (faceActionSlot i b h l).f ((faceActionSlot i b h l).T^[n] z) =
      (b.get l).f ((b.get l).T^[n] (root z)) *
        ∏ e : Nonroot b.length with e.property.choose = l, h e (((diagMap i.T)^[n] z) e.val) := by
  have hr : Function.Semiconj root (faceActionSlot i b h l).T (b.get l).T := fun _ => rfl
  refine congrArg₂ (· * ·) (congrArg (b.get l).f (hr.iterate_right n z)) ?_
  refine Finset.prod_congr rfl ?_
  intro e he
  have hel : e.val l = true := by
    rw [← (Finset.mem_filter.mp he).2]
    exact e.property.choose_spec
  have hv : Function.Semiconj (fun y : Corners b.length X => y e.val)
      (faceActionSlot i b h l).T i.T := by
    intro y
    change (faceActionAt i b l e.val).T (y e.val) = i.T (y e.val)
    simp [faceActionAt, hel]
  have hd : Function.Semiconj (fun y : Corners b.length X => y e.val)
      (diagMap i.T) i.T := fun _ => rfl
  exact congrArg (h e) ((hv.iterate_right n z).trans (hd.iterate_right n z).symm)

/-- The pointwise product in §4.1, before integrating against the root kernel. -/
theorem lifted_term (i : Slot X) (b : List (Slot X)) (h : Nonroot b.length → X → ℂ)
    (n : ℕ) (z : Corners b.length X) :
    term (lifted i b h) n z = term b n (root z) * vertexProd h ((diagMap i.T)^[n] z) := by
  calc
    _ = ∏ l : Fin b.length, ((b.get l).f ((b.get l).T^[n] (root z)) *
          ∏ e : Nonroot b.length with e.property.choose = l, h e (((diagMap i.T)^[n] z) e.val)) := by
      rw [term, lifted, List.map_ofFn, List.prod_ofFn]
      exact Finset.prod_congr rfl fun l _ => faceAction_factor i b h n z l
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_fiberwise Finset.univ
        (fun e : Nonroot b.length => e.property.choose)
        (fun e => h e (((diagMap i.T)^[n] z) e.val)))
      calc
        _ = ((List.ofFn b.get).map (fun j => j.f (j.T^[n] (root z)))).prod := by
          rw [List.map_ofFn, List.prod_ofFn]
          rfl
        _ = _ := by rw [List.ofFn_get]; rfl

end Spatial
