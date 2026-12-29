-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core
public import Spatial.Algebra

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace Spatial
namespace FiniteSlots

universe u
variable {k s r : ℕ} {α : Type*} {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {L : X → ℂ} {q : ℝ≥0∞}

/-! ## Listing the indices

The permutation is constructed on indices. Neither slots nor transformations
need to be distinct. In particular, slots with equal data can have different
exponents and different spatial lengths.
-/

@[simp] theorem length_slots (J : Finset (Fin k)) (a : Fin k → α) :
    (slots J a).length = J.card := by simp [slots]

theorem mem_slots {J : Finset (Fin k)} {a : Fin k → α} {z : α} :
    z ∈ slots J a ↔ ∃ i ∈ J, a i = z := by simp [slots]

theorem slots_congr {J : Finset (Fin k)} {a b : Fin k → α}
    (h : ∀ i ∈ J, a i = b i) : slots J a = slots J b :=
  List.map_congr_left fun i hi => h i (Finset.mem_sort _ |>.mp hi)

/-- The spatial indices, followed by all remaining indices. -/
def indices (J : Finset (Fin k)) : List (Fin k) :=
  J.sort (· ≤ ·) ++ Jᶜ.sort (· ≤ ·)

theorem nodup_indices (J : Finset (Fin k)) : (indices J).Nodup := by
  refine List.nodup_append'.mpr ⟨J.sort_nodup _, Jᶜ.sort_nodup _, ?_⟩
  intro i hi hc
  exact (Finset.mem_compl.mp (Finset.mem_sort _ |>.mp hc)) (Finset.mem_sort _ |>.mp hi)

theorem mem_indices (J : Finset (Fin k)) (i : Fin k) : i ∈ indices J := by
  simp [indices, Classical.em]

theorem map_indices (J : Finset (Fin k)) (a : Fin k → α) :
    (indices J).map a = slots J a ++ slots Jᶜ a := List.map_append

theorem perm_slots (J : Finset (Fin k)) (a : Fin k → α) :
    (slots J a ++ slots Jᶜ a).Perm (List.ofFn a) := by
  rw [← map_indices, List.ofFn_eq_map]
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup (nodup_indices J) (List.nodup_finRange k)).mpr
  simp [mem_indices]

/-- Any prescribed list of values can be assigned to a list of distinct indices. -/
private theorem assign {ι : Type*} {l : List ι} (hl : l.Nodup)
    (b : List α) (hb : b.length = l.length) (d : α) :
    ∃ a : ι → α, l.map a = b := by
  let g (i : Fin l.length) := b.get (i.cast hb.symm)
  refine ⟨Function.extend l.get g (fun _ => d), List.ext_get (by simp [hb]) ?_⟩
  intro i hi hi'
  have h : i < l.length := by simpa using hi
  simpa only [List.get_eq_getElem, List.getElem_map, g, Fin.val_cast] using
    (List.nodup_iff_injective_get.mp hl).extend_apply g (fun _ => d) ⟨i, h⟩

theorem exists_slots (J : Finset (Fin k)) (j b : List (Slot X))
    (hj : j.length = J.card) (hb : b.length = Jᶜ.card) :
    ∃ a : Fin k → Slot X, slots J a = j ∧ slots Jᶜ a = b := by
  obtain ⟨a, ha⟩ := assign (nodup_indices J) (j ++ b) (by simp [indices, hj, hb])
    ⟨MeasurableEquiv.refl X, fun _ => 0⟩
  rw [map_indices] at ha
  exact ⟨a, List.append_inj ha (by simp [hj])⟩

/-! ## Invariance of the inner average and its hypotheses -/

variable (J : Finset (Fin k)) (a : Fin k → Slot X)

theorem A_slots : A (slots J a ++ slots Jᶜ a) = A (List.ofFn a) :=
  perm_A (perm_slots J a)

theorem error_slots : bandDeviation (slots J a ++ slots Jᶜ a) = bandDeviation (List.ofFn a) := by
  funext l C N x
  simp only [bandDeviation, A_slots]

theorem system_iff : System μ (slots J a ++ slots Jᶜ a) ↔ System μ (List.ofFn a) :=
  ⟨fun h => Means.subsys h (fun _ hi => (perm_slots J a).mem_iff.mpr hi),
   fun h => Means.subsys h (fun _ hi => (perm_slots J a).mem_iff.mp hi)⟩

theorem bdd_iff : Bdd (slots J a ++ slots Jᶜ a) ↔ Bdd (List.ofFn a) := by
  simp only [Bdd, (perm_slots J a).mem_iff]

theorem normLimit_iff :
    NormLimit μ q (slots J a ++ slots Jᶜ a) L ↔ NormLimit μ q (List.ofFn a) L := by
  simp only [NormLimit, A_slots]

theorem system_ofFn_iff : System μ (List.ofFn a) ↔
    (∀ i, MeasurePreserving (a i).T μ μ ∧ Measurable (a i).f) ∧
    ∀ i j, Function.Commute (a i).T (a j).T := by
  simp [System, List.mem_ofFn]

theorem bdd_ofFn_iff : Bdd (List.ofFn a) ↔ ∃ D : ℝ, ∀ i x, ‖(a i).f x‖ ≤ D := by
  simp [Bdd, List.mem_ofFn]

/-! ## Independent spatial lengths -/

theorem mean_congr {M M' : Fin k → ℕ} (h : ∀ i ∈ J, M i = M' i) :
    mean J a M = mean J a M' := by rw [mean, mean, slots_congr h]

theorem sides_iff {R : ℕ} (M : Fin k → ℕ) :
    Sides J.card R (slots J M) ↔ ∀ i ∈ J, R ≤ M i := by
  refine ⟨fun h i hi => h.2 _ (mem_slots.mpr ⟨i, hi, rfl⟩), fun h => ⟨length_slots .., ?_⟩⟩
  intro m hm
  obtain ⟨i, hi, rfl⟩ := mem_slots.mp hm
  exact h i hi

theorem joint_iff (v : ℕ → List ℕ → ℝ) :
    Joint J.card v ↔ ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ N ≥ R,
      ∀ M : Fin k → ℕ, (∀ i ∈ J, R ≤ M i) → |v N (slots J M)| < ε := by
  constructor
  · intro h ε hε
    obtain ⟨R, hR⟩ := h ε hε
    exact ⟨R, fun N hN M hM => hR N hN _ ((sides_iff J M).mpr hM)⟩
  · intro h ε hε
    obtain ⟨R, hR⟩ := h ε hε
    refine ⟨R, fun N hN ms hms => ?_⟩
    obtain ⟨M, rfl⟩ := assign (J.sort_nodup (· ≤ ·)) ms (by simpa using hms.1) 0
    exact hR N hN M ((sides_iff J M).mp hms)

theorem result_iff :
    Result μ (dirs (slots J a)) (slots J a ++ slots Jᶜ a) L ↔ Conclusion μ J a L := by
  have hd : (dirs (slots J a)).length = J.card := by simp [dirs]
  simp only [Result, hd, joint_iff, Conclusion, mean, error_slots]

/-! ## Representatives of the norm limit -/

theorem result_congr {D : List (X → X)} {b : List (Slot X)} {L' : X → ℂ}
    (hd : ∀ T ∈ D, MeasurePreserving T μ μ) (he : L =ᵐ[μ] L')
    (h : Result μ D b L) : Result μ D b L' := by
  intro C hC
  have he' (N : ℕ) : ∀ᵐ x ∂μ, Tendsto (fun _ : ℕ => bandDeviation b L C N x)
      atTop (𝓝 (bandDeviation b L' C N x)) := by
    filter_upwards [he] with x hx
    simp only [bandDeviation, hx]
    exact tendsto_const_nhds
  have hall : ∀ᵐ x ∂μ, ∀ N : ℕ, ∀ ms : List ℕ,
      Q D ms (bandDeviation b L C N) x = Q D ms (bandDeviation b L' C N) x := by
    refine ae_all_iff.mpr fun N => ae_all_iff.mpr fun ms => ?_
    filter_upwards [Means.tendsto_Q hd (f := fun _ => bandDeviation b L C N) (he' N) ms] with x hx
    exact tendsto_nhds_unique tendsto_const_nhds hx
  filter_upwards [h C hC, hall] with x hx heq
  simpa only [heq] using hx

/-- A single successful representative suffices, since norm convergence
implies convergence in measure and the finite translates preserve null sets. -/
theorem all_representatives {j b : List (Slot X)} (hq : q ≠ 0)
    (hs : System μ (j ++ b))
    (h : ∃ l, NormLimit μ q (j ++ b) l ∧ Result μ (dirs j) (j ++ b) l)
    (hL : NormLimit μ q (j ++ b) L) : Result μ (dirs j) (j ++ b) L := by
  obtain ⟨l, hl, hr⟩ := h
  have he : l =ᵐ[μ] L := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm (f := A (j ++ b)) (g := l) hq hl.2.2)
    (tendstoInMeasure_of_tendsto_eLpNorm (f := A (j ++ b)) (g := L) hq hL.2.2)
  have hj : j ⊆ j ++ b := fun _ hi => List.mem_append_left _ hi
  exact result_congr (Means.mp (Means.subsys hs hj)) he hr

theorem convergence_iff (hq : q ≠ 0) (hs : System μ (List.ofFn a)) :
    Convergence μ q J a ↔ ∃ L, NormLimit μ q (slots J a ++ slots Jᶜ a) L ∧
      Result μ (dirs (slots J a)) (slots J a ++ slots Jᶜ a) L := by
  constructor
  · rintro ⟨⟨L, hL⟩, h⟩
    exact ⟨L, (normLimit_iff J a).mpr hL, (result_iff J a).mpr (h L hL)⟩
  · rintro ⟨L, hL, hR⟩
    refine ⟨⟨L, (normLimit_iff J a).mp hL⟩, fun l hl => (result_iff J a).mp ?_⟩
    exact all_representatives hq ((system_iff J a).mpr hs) ⟨L, hL, hR⟩
      ((normLimit_iff J a).mpr hl)

/-! ## Bounded inputs -/

/-- The list assertion for a prescribed representative, local to μ.
Definitionally equal to `HolderBounded μ s r`. -/
def ListBounded (μ : Measure X) (s r : ℕ) : Prop :=
  ∀ j b : List (Slot X), j.length = s → b.length = r →
    System μ (j ++ b) → Bdd (j ++ b) → ∀ L, NormLimit μ 2 (j ++ b) L →
      Result μ (dirs j) (j ++ b) L

theorem of_bounded (h : ListBounded μ s r) (J : Finset (Fin k)) (a : Fin k → Slot X)
    (hJ : J.card = s) (hc : Jᶜ.card = r)
    (hs : System μ (List.ofFn a)) (hb : Bdd (List.ofFn a)) {L : X → ℂ}
    (hL : NormLimit μ 2 (List.ofFn a) L) : Conclusion μ J a L :=
  (result_iff J a).mp (h _ _ ((length_slots ..).trans hJ) ((length_slots ..).trans hc)
    ((system_iff J a).mpr hs) ((bdd_iff J a).mpr hb) L ((normLimit_iff J a).mpr hL))

theorem of_rect [IsProbabilityMeasure μ] (h : Rect.{u} s r)
    (J : Finset (Fin k)) (a : Fin k → Slot X) (hJ : J.card = s) (hc : Jᶜ.card = r)
    (hs : System μ (List.ofFn a)) (hb : Bdd (List.ofFn a)) :
    Convergence μ 2 J a :=
  (convergence_iff J a (by norm_num) hs).mpr
    (h μ _ _ ((length_slots ..).trans hJ) ((length_slots ..).trans hc)
      ((system_iff J a).mpr hs) ((bdd_iff J a).mpr hb))

/-- Even a single fixed subset of the required size suffices in the converse:
an arbitrary list can be assigned to the indices in the prescribed order. -/
theorem rect_iff (hJ : J.card = s) (hc : Jᶜ.card = r) :
    Rect.{u} s r ↔ ∀ {Y : Type u} [MeasurableSpace Y] (ν : Measure Y)
      [IsProbabilityMeasure ν] (b : Fin k → Slot Y),
      System ν (List.ofFn b) → Bdd (List.ofFn b) → Convergence ν 2 J b := by
  constructor
  · exact fun h _ _ _ _ b => of_rect h J b hJ hc
  · intro h Y _ ν _ j b hj hb hs hd
    obtain ⟨c, rfl, rfl⟩ := exists_slots J j b (hj.trans hJ.symm) (hb.trans hc.symm)
    have hsys := (system_iff J c).mp hs
    exact (convergence_iff J c (by norm_num) hsys).mp (h ν c hsys ((bdd_iff J c).mp hd))

theorem bounded_iff (hJ : J.card = s) (hc : Jᶜ.card = r) :
    ListBounded μ s r ↔ ∀ b : Fin k → Slot X,
      System μ (List.ofFn b) → Bdd (List.ofFn b) → ∀ l,
      NormLimit μ 2 (List.ofFn b) l → Conclusion μ J b l := by
  constructor
  · exact fun h b hs hb _ => of_bounded h J b hJ hc hs hb
  · intro h j b hj hb hs hd l hl
    obtain ⟨c, rfl, rfl⟩ := exists_slots J j b (hj.trans hJ.symm) (hb.trans hc.symm)
    exact (result_iff J c).mpr (h c ((system_iff J c).mp hs) ((bdd_iff J c).mp hd)
      l ((normLimit_iff J c).mp hl))

/-! ## Reindexing exponents -/

theorem length_append_slots :
    (slots J a ++ slots Jᶜ a).length = (indices J).length := by
  rw [← map_indices, List.length_map]

/-- Send each position in the concatenation back to its original index. -/
def indexEquiv : Fin (slots J a ++ slots Jᶜ a).length ≃ Fin k :=
  (finCongr (length_append_slots J a)).trans
    (List.Nodup.getEquivOfForallMemList _ (nodup_indices J) (mem_indices J))

theorem get_slots (i : Fin (slots J a ++ slots Jᶜ a).length) :
    (slots J a ++ slots Jᶜ a).get i = a (indexEquiv J a i) := by
  have he := i.isLt.trans_eq (length_append_slots J a)
  change (slots J a ++ slots Jᶜ a)[i.val] = a ((indices J)[i.val]'he)
  simp only [← map_indices, List.getElem_map]

theorem getElem_indices_mem {n : ℕ} (he : n < (indices J).length) :
    (indices J)[n] ∈ J ↔ n < J.card := by
  rw [← J.length_sort (· ≤ ·)]
  unfold indices at he ⊢
  by_cases hi : n < (J.sort (· ≤ ·)).length
  · rw [List.getElem_append_left hi]
    exact iff_of_true ((Finset.mem_sort _).mp (List.getElem_mem _)) hi
  · rw [List.getElem_append_right (le_of_not_gt hi)]
    exact iff_of_false (Finset.mem_compl.mp ((Finset.mem_sort _).mp (List.getElem_mem _))) hi

theorem indexEquiv_mem (i : Fin (slots J a ++ slots Jᶜ a).length) :
    indexEquiv J a i ∈ J ↔ i.val < (slots J a).length := by
  simp only [length_slots]
  exact getElem_indices_mem J (i.isLt.trans_eq (length_append_slots J a))

theorem dim_indexEquiv (i : Fin (slots J a ++ slots Jᶜ a).length) :
    dim J (indexEquiv J a i) =
      if i.val < (slots J a).length then (slots J a).length else (slots J a).length + 1 := by
  simp only [dim, indexEquiv_mem, length_slots]

theorem sum_inv (p : Fin k → ℝ≥0∞) :
    ∑ i, (p (indexEquiv J a i)).toReal⁻¹ = ∑ i, (p i).toReal⁻¹ :=
  (indexEquiv J a).sum_comp (fun i => (p i).toReal⁻¹)

/-! ## Unbounded inputs

Both versions are instances of one change of indices. The hypotheses on
the sum and on an individual function are parameters of this change.
-/

/-- List form of the L¹ assertion. The first argument of I is the number
of lengths for this slot. -/
def ListInputs (μ : Measure X) (s r : ℕ)
    (P : ℝ → Prop) (I : ℕ → ℝ≥0∞ → (X → ℂ) → Prop) : Prop :=
  ∀ j b : List (Slot X), j.length = s → b.length = r →
    System μ (j ++ b) → ∀ p : Fin (j ++ b).length → ℝ≥0∞,
    P (∑ i, (p i).toReal⁻¹) →
    (∀ i, I (if i.val < j.length then j.length else j.length + 1)
      (p i) ((j ++ b).get i).f) →
    ∃ l, NormLimit μ 1 (j ++ b) l ∧ Result μ (dirs j) (j ++ b) l

theorem inputs_iff (hJ : J.card = s) (hc : Jᶜ.card = r)
    (P : ℝ → Prop) (I : ℕ → ℝ≥0∞ → (X → ℂ) → Prop) :
    ListInputs μ s r P I ↔
    ∀ c : Fin k → Slot X, System μ (List.ofFn c) → ∀ p : Fin k → ℝ≥0∞,
      P (∑ i, (p i).toReal⁻¹) →
      (∀ i, I (dim J i) (p i) (c i).f) → Convergence μ 1 J c := by
  constructor
  · intro h c hs p hp hi
    refine (convergence_iff J c one_ne_zero hs).mpr
      (h _ _ ((length_slots ..).trans hJ) ((length_slots ..).trans hc)
        ((system_iff J c).mpr hs) (fun i => p (indexEquiv J c i)) ?_ ?_)
    · rwa [sum_inv]
    · intro i
      simpa only [get_slots, dim_indexEquiv] using hi (indexEquiv J c i)
  · intro h j b hj hb
    obtain ⟨c, rfl, rfl⟩ := exists_slots J j b (hj.trans hJ.symm) (hb.trans hc.symm)
    intro hs p hp hi
    have hsys := (system_iff J c).mp hs
    refine (convergence_iff J c one_ne_zero hsys).mp
      (h c hsys (fun i => p ((indexEquiv J c).symm i)) ?_ ?_)
    · rwa [(indexEquiv J c).symm.sum_comp (fun i => (p i).toReal⁻¹)]
    · intro i
      obtain ⟨i, rfl⟩ := (indexEquiv J c).surjective i
      simpa only [get_slots, dim_indexEquiv, Equiv.symm_apply_apply] using hi i

/-- The list theorem in the form delivered by `holder_unbounded_log`. -/
def ListLog (μ : Measure X) (s r : ℕ) : Prop :=
  ListInputs μ s r (· ≤ 1) (LogInput μ)

/-- The list theorem in the form delivered by `holder_unbounded_strict`. -/
def ListStrict (μ : Measure X) (s r : ℕ) : Prop :=
  ListInputs μ s r (· < 1) (fun _ p f => 1 ≤ p ∧ MemLp f p μ)

theorem log_iff (hJ : J.card = s) (hc : Jᶜ.card = r) :
    ListLog μ s r ↔ ∀ c : Fin k → Slot X, System μ (List.ofFn c) →
      ∀ p : Fin k → ℝ≥0∞, (∑ i, (p i).toReal⁻¹ ≤ 1) →
      (∀ i, LogInput μ (dim J i) (p i) (c i).f) → Convergence μ 1 J c :=
  inputs_iff J hJ hc (· ≤ 1) (LogInput μ)

theorem strict_iff (hJ : J.card = s) (hc : Jᶜ.card = r) :
    ListStrict μ s r ↔ ∀ c : Fin k → Slot X, System μ (List.ofFn c) →
      ∀ p : Fin k → ℝ≥0∞, (∑ i, (p i).toReal⁻¹ < 1) →
      (∀ i, 1 ≤ p i ∧ MemLp (c i).f (p i) μ) → Convergence μ 1 J c :=
  inputs_iff J hJ hc (· < 1) (fun _ p f => 1 ≤ p ∧ MemLp f p μ)

theorem of_log (h : ListLog μ s r) (J : Finset (Fin k)) (a : Fin k → Slot X)
    (hJ : J.card = s) (hc : Jᶜ.card = r) (hs : System μ (List.ofFn a))
    (p : Fin k → ℝ≥0∞) (hp : ∑ i, (p i).toReal⁻¹ ≤ 1)
    (hi : ∀ i, LogInput μ (dim J i) (p i) (a i).f) : Convergence μ 1 J a :=
  (log_iff J hJ hc).mp h a hs p hp hi

/-- With strict inequality, even the infinite exponents only require MemLp. -/
theorem of_strict (h : ListStrict μ s r) (J : Finset (Fin k)) (a : Fin k → Slot X)
    (hJ : J.card = s) (hc : Jᶜ.card = r) (hs : System μ (List.ofFn a))
    (p : Fin k → ℝ≥0∞) (hp : ∑ i, (p i).toReal⁻¹ < 1)
    (hi : ∀ i, 1 ≤ p i ∧ MemLp (a i).f (p i) μ) : Convergence μ 1 J a :=
  (strict_iff J hJ hc).mp h a hs p hp hi

end FiniteSlots
end Spatial
