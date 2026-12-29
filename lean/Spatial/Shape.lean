-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Spatial

variable {X : Type*} [MeasurableSpace X]

/-- A pointwise bounded measurable representative of a real L∞ function. -/
def ShapeBounded (g : X → ℝ) : Prop :=
  Measurable g ∧ ∃ D : ℝ, ∀ x, |g x| ≤ D

variable {ι : Type*} [Preorder ι]

/-- The operator hypotheses of §4.3 on representatives, indexed by natural numbers
or more generally by a preorder. Each a.e. statement permits
its own exceptional set. In particular the threshold for invariance is uniform in the
unit ball, while its exceptional set may depend on the input function. -/
structure ShapeAverages (μ : Measure X) (J : List (X → X))
    (P : ι → (X → ℝ) → X → ℝ) : Prop where
  measurable : ∀ b g, ShapeBounded g → Measurable (P b g)
  contract : ∀ b g, Measurable g → ∀ D : ℝ, (∀ x, |g x| ≤ D) →
    ∀ᵐ x ∂μ, |P b g x| ≤ D
  positive : ∀ b g, ShapeBounded g → (∀ x, 0 ≤ g x) → ∀ᵐ x ∂μ, 0 ≤ P b g x
  add : ∀ b g h, ShapeBounded g → ShapeBounded h →
    P b (fun x => g x + h x) =ᵐ[μ] fun x => P b g x + P b h x
  smul : ∀ b (c : ℝ) g, ShapeBounded g →
    P b (fun x => c * g x) =ᵐ[μ] fun x => c * P b g x
  congr : ∀ b g h, ShapeBounded g → ShapeBounded h → g =ᵐ[μ] h → P b g =ᵐ[μ] P b h
  integral : ∀ b g, ShapeBounded g → (∫ x, P b g x ∂μ) = ∫ x, g x ∂μ
  fixed : ∀ g, ShapeBounded g →
    ∀ᵐ x ∂μ, ∃ l : ℝ, Tendsto (fun b => P b g x) atTop (𝓝 l)
  invariant : ∀ T ∈ J, ∃ q : ℕ, 0 < q ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ b in atTop, ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
      ∀ᵐ x ∂μ, |P b (fun y => g (T^[q] y) - g y) x| ≤ ε

variable {μ : Measure X} {J : List (X → X)} {P : ι → (X → ℝ) → X → ℝ}

/-! ### Bounds on representatives and finite averages -/

private theorem shape_sum_abs {f : ℕ → ℝ} {D : ℝ} {M : ℕ}
    (hf : ∀ m < M, |f m| ≤ D) :
    |∑ m ∈ Finset.range M, f m| ≤ (M : ℝ) * D := by
  calc
    _ ≤ ∑ m ∈ Finset.range M, |f m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.range M, D :=
      Finset.sum_le_sum fun m hm => hf m (Finset.mem_range.mp hm)
    _ = _ := by simp

private theorem shape_mean_abs {f : ℕ → ℝ} {D : ℝ} {M : ℕ} (hD : 0 ≤ D)
    (hf : ∀ m < M, |f m| ≤ D) :
    |(M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, f m| ≤ D := by
  by_cases hm : M = 0
  · simpa [hm] using hD
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (M : ℝ)⁻¹)]
  exact (inv_mul_le_iff₀ (by positivity : 0 < (M : ℝ))).mpr (shape_sum_abs hf)

private theorem shape_Q_meas (hJ : ∀ T ∈ J, Measurable T)
    {g : X → ℝ} (hg : Measurable g) (ms : List ℕ) : Measurable (Q J ms g) := by
  induction J generalizing ms with
  | nil => exact hg
  | cons T Ts ih =>
    cases ms with
    | nil => exact hg
    | cons M Ms =>
      have hm := ih (fun S hS => hJ S (List.mem_cons_of_mem _ hS)) Ms
      have ht := hJ T List.mem_cons_self
      exact measurable_const.mul (Finset.measurable_sum _ fun m _ => hm.comp (ht.iterate (m+1)))

omit [MeasurableSpace X] in
private theorem shape_Q_abs {g : X → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hg : ∀ x, |g x| ≤ D) (J : List (X → X)) (ms : List ℕ) :
    ∀ x, |Q J ms g x| ≤ D := by
  induction J generalizing ms with
  | nil => exact hg
  | cons T Ts ih =>
    cases ms with
    | nil => exact hg
    | cons M Ms =>
      exact fun x => shape_mean_abs (M := M) (f := fun m => Q Ts Ms g (T^[m+1] x))
        hD (fun _ _ => ih Ms _)

omit [MeasurableSpace X] in
private theorem shape_Q_nonneg {g : X → ℝ} (hg : ∀ x, 0 ≤ g x)
    (J : List (X → X)) (ms : List ℕ) : ∀ x, 0 ≤ Q J ms g x := by
  induction J generalizing ms with
  | nil => exact hg
  | cons T Ts ih =>
    cases ms with
    | nil => exact hg
    | cons M Ms =>
      intro x
      rw [Q, avg]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ih Ms _)

private theorem ShapeBounded.sub {g h : X → ℝ} (hg : ShapeBounded g) (hh : ShapeBounded h) :
    ShapeBounded (fun x => g x - h x) := by
  obtain ⟨mg, D, bg⟩ := hg
  obtain ⟨mh, E, bh⟩ := hh
  exact ⟨mg.sub mh, D + E, fun x => (abs_sub _ _).trans (add_le_add (bg x) (bh x))⟩

private theorem ShapeBounded.mul {g : X → ℝ} (hg : ShapeBounded g) (c : ℝ) :
    ShapeBounded (fun x => c * g x) := by
  obtain ⟨mg, D, bg⟩ := hg
  refine ⟨measurable_const.mul mg, |c| * D, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bg x) (abs_nonneg c)

private theorem shape_map_sub (hP : ShapeAverages μ J P) (b : ι) {g h : X → ℝ}
    (hg : ShapeBounded g) (hh : ShapeBounded h) :
    P b (fun y => g y - h y) =ᵐ[μ] fun x => P b g x - P b h x := by
  filter_upwards [hP.add b _ _ (hg.sub hh) hh] with x hx
  exact eq_sub_iff_add_eq.mpr (by simpa only [sub_add_cancel] using hx.symm)

private theorem shape_mono (hP : ShapeAverages μ J P) (b : ι) {g h : X → ℝ}
    (hg : ShapeBounded g) (hh : ShapeBounded h) (hle : ∀ x, g x ≤ h x) :
    ∀ᵐ x ∂μ, P b g x ≤ P b h x := by
  filter_upwards [hP.positive b _ (hh.sub hg) (fun x => sub_nonneg.mpr (hle x)),
    shape_map_sub hP b hh hg] with x hx heq
  exact sub_nonneg.mp (heq ▸ hx : 0 ≤ P b h x - P b g x)

private theorem shape_sum_bdd {f : ℕ → X → ℝ} {D : ℝ}
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i x, |f i x| ≤ D) (M : ℕ) :
    ShapeBounded (fun x => ∑ i ∈ Finset.range M, f i x) :=
  ⟨Finset.measurable_sum _ (fun i _ => hm i), (M : ℝ) * D,
    fun x => shape_sum_abs (f := fun i => f i x) (fun i _ => hb i x)⟩

private theorem shape_map_avg (hP : ShapeAverages μ J P) (b : ι)
    {S : X → X} (hS : Measurable S) (M : ℕ) {g : X → ℝ} (hg : ShapeBounded g) :
    P b (avg S M g) =ᵐ[μ] fun x =>
      (M : ℝ)⁻¹ * ∑ i ∈ Finset.range M, P b (fun y => g (S^[i+1] y)) x := by
  obtain ⟨mg, D, bg⟩ := hg
  let f (i : ℕ) (y : X) := g (S^[i+1] y)
  have hm : ∀ i, Measurable (f i) := fun i => mg.comp (hS.iterate (i+1))
  have hb : ∀ i x, |f i x| ≤ D := fun _ _ => bg _
  have hsum : ∀ n : ℕ, P b (fun y => ∑ i ∈ Finset.range n, f i y) =ᵐ[μ]
      fun x => ∑ i ∈ Finset.range n, P b (f i) x := by
    intro n
    induction n with
    | zero =>
      simpa using hP.smul b 0 g ⟨mg, D, bg⟩
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      filter_upwards [hP.add b _ _ (shape_sum_bdd hm hb n) ⟨hm n, D, hb n⟩, ih] with x ha hi
      exact ha.trans (congrArg (· + P b (f n) x) hi)
  filter_upwards [hP.smul b (M : ℝ)⁻¹ _ (shape_sum_bdd hm hb M), hsum M] with x ha hs
  exact ha.trans (congrArg ((M : ℝ)⁻¹ * ·) hs)

/-! ### Uniform insertion inside the operators -/

private def shapeInv (μ : Measure X) (P : ι → (X → ℝ) → X → ℝ) (S : X → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
    ∀ᵐ x ∂μ, |P b (fun y => g (S y) - g y) x| ≤ ε

private theorem shape_step (hP : ShapeAverages μ J P) {S : X → X} (hS : Measurable S)
    (hi : shapeInv μ P S) {D : ℝ} (hD : 0 < D) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b in atTop, ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ D) →
      ∀ᵐ x ∂μ, |P b (fun y => g (S y)) x - P b g x| ≤ δ := by
  filter_upwards [hi (δ / D) (div_pos hδ hD)] with b hb
  intro g mg bg
  have hg : ShapeBounded g := ⟨mg, D, bg⟩
  have hs : ShapeBounded (fun y => g (S y)) := ⟨mg.comp hS, D, fun _ => bg _⟩
  have hscale : ∀ x, |D⁻¹ * g x| ≤ 1 := by
    intro x
    rw [abs_mul, abs_of_pos (inv_pos.mpr hD), inv_mul_le_iff₀ hD, mul_one]
    exact bg x
  have hsmall := hb (fun x => D⁻¹ * g x) (measurable_const.mul mg) hscale
  simp only [← mul_sub] at hsmall
  filter_upwards [hsmall, hP.smul b D⁻¹ _ (hs.sub hg), shape_map_sub hP b hs hg]
    with x hx hm heq
  rw [hm, heq, abs_mul, abs_of_pos (inv_pos.mpr hD), inv_mul_eq_div] at hx
  exact (div_le_div_iff_of_pos_right hD).mp hx

omit [Preorder ι] in
/-- All iterates use a single threshold in b. The a.e. statements only need to be
intersected over the countably many iterates of the particular test function. -/
private theorem shape_iterates {b : ι} {S : X → X} (hS : Measurable S) {D δ : ℝ}
    (hb : ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ D) →
      ∀ᵐ x ∂μ, |P b (fun y => g (S y)) x - P b g x| ≤ δ)
    {g : X → ℝ} (mg : Measurable g) (bg : ∀ x, |g x| ≤ D) :
    ∀ᵐ x ∂μ, ∀ i : ℕ, |P b (fun y => g (S^[i] y)) x - P b g x| ≤ (i : ℝ) * δ := by
  refine ae_all_iff.mpr fun i => ?_
  induction i with
  | zero => simp
  | succ i ih =>
    filter_upwards [ih, hb (fun y => g (S^[i] y)) (mg.comp (hS.iterate i)) (fun _ => bg _)]
      with x hx hs
    calc
      _ ≤ |P b (fun y => g (S^[i.succ] y)) x - P b (fun y => g (S^[i] y)) x| +
          |P b (fun y => g (S^[i] y)) x - P b g x| := abs_sub_le _ _ _
      _ ≤ δ + (i : ℝ) * δ := add_le_add hs hx
      _ = _ := by push_cast; ring

private theorem shape_insert_avg (hP : ShapeAverages μ J P) {S : X → X}
    (hS : Measurable S) (hi : shapeInv μ P S) {H : ℕ} (hH : 0 < H)
    {D : ℝ} (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ D) →
      ∀ᵐ x ∂μ, |P b (avg S H g) x - P b g x| ≤ ε := by
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have hδ := div_pos hε hH'
  filter_upwards [shape_step hP hS hi hD hδ] with b hb
  intro g mg bg
  filter_upwards [shape_iterates hS hb mg bg, shape_map_avg hP b hS H ⟨mg, D, bg⟩] with x hx hm
  let f (i : ℕ) := P b (fun y => g (S^[i+1] y)) x - P b g x
  have hf : ∀ i < H, |f i| ≤ ε := by
    intro i hi'
    calc
      _ ≤ ((i + 1 : ℕ) : ℝ) * (ε / H) := hx (i+1)
      _ ≤ (H : ℝ) * (ε / H) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hi')) hδ.le
      _ = ε := mul_div_cancel₀ ε hH'.ne'
  rw [hm]
  have heq : (H : ℝ)⁻¹ * ∑ i ∈ Finset.range H, f i =
      (H : ℝ)⁻¹ * (∑ i ∈ Finset.range H, P b (fun y => g (S^[i+1] y)) x) - P b g x := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hH'.ne']
  rw [← heq]
  exact shape_mean_abs hε.le hf

private theorem shape_insert_list (hP : ShapeAverages μ J P) (I : List (X → X))
    (hi : ∀ S ∈ I, Measurable S ∧ shapeInv μ P S) {H : ℕ} (hH : 0 < H)
    {D : ℝ} (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ D) →
      ∀ᵐ x ∂μ, |P b (Q I (List.replicate I.length H) g) x - P b g x| ≤ ε := by
  induction I generalizing ε with
  | nil => simp [Q, hε.le]
  | cons S Ss ih =>
    have hs := hi S List.mem_cons_self
    have ht : ∀ T ∈ Ss, Measurable T ∧ shapeInv μ P T :=
      fun T hT => hi T (List.mem_cons_of_mem _ hT)
    have hp := half_pos hε
    filter_upwards [shape_insert_avg hP hs.1 hs.2 hH hD hp, ih ht hp] with b ha hr
    intro g mg bg
    let ms := List.replicate Ss.length H
    have hm := shape_Q_meas (J := Ss) (fun T hT => (ht T hT).1) mg ms
    filter_upwards [ha _ hm (shape_Q_abs hD.le bg Ss ms), hr g mg bg] with x hx hy
    rw [List.length_cons, List.replicate_succ, Q]
    exact (abs_sub_le _ (P b (Q Ss ms g) x) _).trans
      ((add_le_add hx hy).trans_eq (add_halves ε))

/-- For each occurrence of a direction choose a positive power. At every fixed
positive length, inserting the corresponding product of means costs o(1),
uniformly over any bounded ball of test functions. -/
theorem ShapeAverages.insert (hP : ShapeAverages μ J P) (hJ : ∀ T ∈ J, Measurable T) :
    ∃ q : (X → X) → ℕ, (∀ T ∈ J, 0 < q T) ∧
      ∀ H : ℕ, 0 < H → ∀ D : ℝ, 0 < D → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ b in atTop, ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ D) →
          ∀ᵐ x ∂μ, |P b (Q (J.map fun T => T^[q T]) (List.replicate J.length H) g) x -
            P b g x| ≤ ε := by
  classical
  choose! q hq hi using hP.invariant
  refine ⟨q, hq, fun H hH D hD ε hε => ?_⟩
  have hp : ∀ S ∈ J.map (fun T => T^[q T]), Measurable S ∧ shapeInv μ P S := by
    intro S hS
    obtain ⟨T, ht, rfl⟩ := List.mem_map.mp hS
    exact ⟨(hJ T ht).iterate _, hi T ht⟩
  simpa only [List.length_map] using shape_insert_list hP _ hp hH hD hε

/-! ### Domination by a rectangle -/

/-- In the last block of q positive indices the last term is one of the terms
of the full sum. This handles the indexing from 1, including the right endpoint. -/
private theorem shape_stride_sum (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) {q : ℕ}
    (hq : 0 < q) (H : ℕ) :
    ∑ m ∈ Finset.range H, f (q * (m+1)) ≤ ∑ m ∈ Finset.range (q*H), f (m+1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    let k := q * (H+1) - 1
    have hk : k + 1 = q * (H+1) := Nat.sub_add_cancel (Nat.mul_pos hq (Nat.succ_pos H))
    have hle : q * H ≤ k := by dsimp [k]; rw [Nat.mul_succ]; omega
    rw [Finset.sum_range_succ]
    calc
      _ ≤ ∑ m ∈ Finset.range k, f (m+1) + f (k+1) := by
        rw [hk]
        exact add_le_add_left (ih.trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hle) (fun _ _ _ => hf _))) _
      _ = _ := by rw [← Finset.sum_range_succ, hk]

omit [MeasurableSpace X] in
private theorem shape_stride_avg (T : X → X) {q : ℕ} (hq : 0 < q) (H : ℕ)
    {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) (x : X) :
    avg (T^[q]) H g x ≤ (q : ℝ) * avg T (q*H) g x := by
  have hs := shape_stride_sum (fun i => g (T^[i] x)) (fun _ => hg _) hq H
  simp only [Function.iterate_mul] at hs
  calc
    _ ≤ (H : ℝ)⁻¹ * ∑ m ∈ Finset.range (q*H), g (T^[m+1] x) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [avg, Nat.cast_mul, mul_inv, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ (by positivity : (q : ℝ) ≠ 0), one_mul]

omit [MeasurableSpace X] in
private theorem shape_avg_le_mul (S : X → X) (H : ℕ) {g h : X → ℝ} {c : ℝ}
    (hle : ∀ x, g x ≤ c * h x) (x : X) : avg S H g x ≤ c * avg S H h x := by
  unfold avg
  rw [mul_left_comm c]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => hle _

omit [MeasurableSpace X] in
/-- A product of means along powers is pointwise dominated on nonnegative inputs
by the corresponding rectangle times the product of the powers. -/
theorem shape_power_domination (q : (X → X) → ℕ) (hq : ∀ T ∈ J, 0 < q T)
    (H : ℕ) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) (x : X) :
    Q (J.map fun T => T^[q T]) (List.replicate J.length H) g x ≤
      ((J.map q).prod : ℝ) * Q J (J.map fun T => q T * H) g x := by
  induction J generalizing x with
  | nil => simp [Q]
  | cons T Ts ih =>
    have ht := hq T List.mem_cons_self
    have hr : ∀ S ∈ Ts, 0 < q S := fun S hS => hq S (List.mem_cons_of_mem _ hS)
    simp only [List.map_cons, List.length_cons, List.replicate_succ, List.prod_cons,
      Nat.cast_mul, Q]
    calc
      _ ≤ ((Ts.map q).prod : ℝ) * avg (T^[q T]) H (Q Ts (Ts.map fun S => q S * H) g) x :=
        shape_avg_le_mul _ _ (ih hr) x
      _ ≤ ((Ts.map q).prod : ℝ) * ((q T : ℝ) *
          avg T (q T * H) (Q Ts (Ts.map fun S => q S * H) g) x) :=
        mul_le_mul_of_nonneg_left (shape_stride_avg T ht H (shape_Q_nonneg hg _ _) x)
          (by positivity)
      _ = _ := by rw [mul_left_comm, mul_assoc]

omit [MeasurableSpace X] in
private theorem shape_sides (q : (X → X) → ℕ) (hq : ∀ T ∈ J, 0 < q T) (H : ℕ) :
    Sides J.length H (J.map fun T => q T * H) := by
  refine ⟨List.length_map _, ?_⟩
  intro m hm
  obtain ⟨T, ht, rfl⟩ := List.mem_map.mp hm
  exact Nat.le_mul_of_pos_left _ (hq T ht)

omit [MeasurableSpace X] in
private theorem shape_prod_pos (q : (X → X) → ℕ) (hq : ∀ T ∈ J, 0 < q T) :
    0 < ((J.map q).prod : ℝ) := by
  induction J with
  | nil => simp
  | cons T Ts ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    exact mul_pos (by exact_mod_cast hq T List.mem_cons_self)
      (ih fun S hS => hq S (List.mem_cons_of_mem _ hS))

/-! ### The countable rectangular tail -/

variable {e : ℕ → X → ℝ}

/-- Supremum over *all* inner and spatial lengths at least H, with exactly
one spatial length for each entry of J. Used with uniformly bounded inputs. -/
def shapeTail (J : List (X → X)) (e : ℕ → X → ℝ) (H : ℕ) (x : X) : ℝ :=
  ⨆ p : {p : ℕ × List ℕ // H ≤ p.1 ∧ Sides J.length H p.2}, Q J p.val.2 (e p.val.1) x

private theorem shape_replicate_sides (s H : ℕ) : Sides s H (List.replicate s H) := by
  refine ⟨List.length_replicate, ?_⟩
  intro m hm
  exact le_of_eq (List.eq_of_mem_replicate hm).symm

private theorem shape_index_nonempty (s H : ℕ) :
    Nonempty {p : ℕ × List ℕ // H ≤ p.1 ∧ Sides s H p.2} :=
  ⟨⟨(H, List.replicate s H), le_rfl, shape_replicate_sides s H⟩⟩

omit [MeasurableSpace X] in
theorem shape_le_tail {D : ℝ} (hD : 0 ≤ D) (hb : ∀ N x, |e N x| ≤ D)
    {H N : ℕ} (hN : H ≤ N) {ms : List ℕ} (hm : Sides J.length H ms) (x : X) :
    Q J ms (e N) x ≤ shapeTail J e H x := by
  unfold shapeTail
  let p : {p : ℕ × List ℕ // H ≤ p.1 ∧ Sides J.length H p.2} := ⟨(N, ms), hN, hm⟩
  refine le_ciSup (f := fun p => Q J p.val.2 (e p.val.1) x) ?_ p
  exact ⟨D, Set.forall_mem_range.mpr fun p =>
    le_of_abs_le (shape_Q_abs hD (hb p.val.1) J p.val.2 x)⟩

private theorem shape_tail_meas (hJ : ∀ T ∈ J, Measurable T)
    (he : ∀ N, Measurable (e N)) (H : ℕ) : Measurable (shapeTail J e H) :=
  Measurable.iSup fun p => shape_Q_meas hJ (he p.val.1) p.val.2

omit [MeasurableSpace X] in
private theorem shape_tail_nonneg {D : ℝ} (hD : 0 ≤ D) (hb : ∀ N x, |e N x| ≤ D)
    (hen : ∀ N x, 0 ≤ e N x) (J : List (X → X)) (H : ℕ) (x : X) :
    0 ≤ shapeTail J e H x :=
  (shape_Q_nonneg (hen H) J _ x).trans
    (shape_le_tail hD hb le_rfl (shape_replicate_sides J.length H) x)

omit [MeasurableSpace X] in
private theorem shape_tail_abs {D : ℝ} (hD : 0 ≤ D) (hb : ∀ N x, |e N x| ≤ D)
    (hen : ∀ N x, 0 ≤ e N x) (J : List (X → X)) (H : ℕ) (x : X) :
    |shapeTail J e H x| ≤ D := by
  rw [abs_of_nonneg (shape_tail_nonneg hD hb hen J H x)]
  have := shape_index_nonempty J.length H
  exact ciSup_le fun p => le_of_abs_le (shape_Q_abs hD (hb p.val.1) J p.val.2 x)

omit [MeasurableSpace X] in
theorem shape_tail_tendsto {D : ℝ} (hD : 0 ≤ D) (hb : ∀ N x, |e N x| ≤ D)
    (hen : ∀ N x, 0 ≤ e N x) {x : X}
    (hj : Joint J.length (fun N ms => Q J ms (e N) x)) :
    Tendsto (fun H => shapeTail J e H x) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun H =>
    ha.trans_le (shape_tail_nonneg hD hb hen J H x), fun ε hε => ?_⟩
  obtain ⟨R, hr⟩ := hj _ (half_pos hε)
  filter_upwards [eventually_ge_atTop R] with H hH
  have := shape_index_nonempty J.length H
  refine lt_of_le_of_lt (ciSup_le ?_) (half_lt_self hε)
  intro p
  exact le_of_abs_le (hr _ (hH.trans p.property.1) _
    ⟨p.property.2.1, fun m hm => hH.trans (p.property.2.2 m hm)⟩).le

/-! ### Passing from small tails to small operator values -/

section Countable
variable [Countable ι] [Nonempty ι] [IsDirectedOrder ι]

private theorem shape_fixed_limit [IsFiniteMeasure μ] (hP : ShapeAverages μ J P)
    {g : X → ℝ} (mg : Measurable g) (ng : ∀ x, 0 ≤ g x)
    {D : ℝ} (bg : ∀ x, |g x| ≤ D) :
    ∃ L : X → ℝ, Measurable L ∧ Integrable L μ ∧
      (∀ᵐ x ∂μ, 0 ≤ L x ∧ Tendsto (fun b => P b g x) atTop (𝓝 (L x))) ∧
      (∫ x, L x ∂μ) = ∫ x, g x ∂μ := by
  have hg : ShapeBounded g := ⟨mg, D, bg⟩
  let L (x : X) := limsup (fun b => P b g x) atTop
  have hm : Measurable L := Measurable.limsup' (fun b => hP.measurable b g hg)
    atTop_countable_basis (fun _ => Set.to_countable _)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun b => P b g x) atTop (𝓝 (L x)) := by
    filter_upwards [hP.fixed g hg] with x hx
    obtain ⟨l, hl⟩ := hx
    unfold L
    rw [hl.limsup_eq]
    exact hl
  have hb (b : ι) : ∀ᵐ x ∂μ, ‖P b g x‖ ≤ D := by
    simpa only [Real.norm_eq_abs] using hP.contract b g mg D bg
  have hli : Integrable L μ := by
    refine Integrable.of_bound hm.aestronglyMeasurable D ?_
    filter_upwards [ht, ae_all_iff.mpr hb] with x hx hx'
    exact le_of_tendsto' hx.norm hx'
  refine ⟨L, hm, hli, ?_, ?_⟩
  · filter_upwards [ht, ae_all_iff.mpr (fun b => hP.positive b g hg ng)] with x hx hx'
    exact ⟨ge_of_tendsto' hx hx', hx⟩
  · have hi := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := fun b => P b g)
      (f := L) (fun _ => D)
      (.of_forall fun b => (hP.measurable b g hg).aestronglyMeasurable)
      (.of_forall hb) (integrable_const D) ht
    simp only [hP.integral _ g hg] at hi
    exact tendsto_nhds_unique hi tendsto_const_nhds

/-- For a countable family with integrals tending to zero, the pointwise infimum of
the nonnegative fixed-input limits vanishes a.e. No uniformity in the convergence
of the individual test functions is needed. -/
private theorem shape_small [IsFiniteMeasure μ] (hP : ShapeAverages μ J P)
    {f : ℕ → X → ℝ} (hm : ∀ i, Measurable (f i)) (hn : ∀ i x, 0 ≤ f i x)
    {D : ℝ} (hb : ∀ i x, |f i x| ≤ D)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ i : ℕ, ∀ᶠ b in atTop, P b (f i) x < ε := by
  choose L ml il hl heq using fun i => shape_fixed_limit hP (hm i) (hn i) (hb i)
  have hi : Tendsto (fun i => ∫ x, L i x ∂μ) atTop (𝓝 0) := by
    have hi' := tendsto_integral_of_dominated_convergence (μ := μ) (F := f)
      (f := fun _ => 0) (fun _ => D) (fun i => (hm i).aestronglyMeasurable)
      (integrable_const D) (fun i => ae_of_all μ fun x => by
        simpa only [Real.norm_eq_abs] using hb i x) ht
    simpa only [heq, integral_zero] using hi'
  let l (x : X) := ⨅ i, L i x
  have hml : Measurable l := Measurable.iInf ml
  have hall : ∀ᵐ x ∂μ, 0 ≤ l x ∧ ∀ i, l x ≤ L i x := by
    filter_upwards [ae_all_iff.mpr hl] with x hx
    have hbd : BddBelow (Set.range fun i => L i x) :=
      ⟨0, Set.forall_mem_range.mpr fun i => (hx i).1⟩
    exact ⟨le_ciInf fun i => (hx i).1, fun i => ciInf_le hbd i⟩
  have hn' : 0 ≤ᵐ[μ] l := hall.mono fun _ hx => hx.1
  have hil : Integrable l μ := by
    refine (il 0).mono' hml.aestronglyMeasurable ?_
    filter_upwards [hall] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2 0
  have hz : l =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hn' hil).mp
    refine le_antisymm (ge_of_tendsto' hi fun i => ?_) (integral_nonneg_of_ae hn')
    exact integral_mono_ae hil (il i) (hall.mono fun _ hx => hx.2 i)
  filter_upwards [hz, ae_all_iff.mpr hl] with x hx hx'
  intro ε hε
  have hlt : (⨅ i, L i x) < ε := lt_of_eq_of_lt hx hε
  obtain ⟨i, hi'⟩ := exists_lt_of_ciInf_lt hlt
  exact ⟨i, (hx' i).2.eventually (gt_mem_nhds hi')⟩

/-! ### A single conull set for independent lengths -/

private theorem shape_ae_estimate {F : ι → ℕ → X → ℝ} {G : ι → X → ℝ} {H : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, ∀ N ≥ H, ∀ᵐ x ∂μ, F b N x ≤ G b x + ε) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, ∀ N ≥ H, F b N x ≤ G b x + ε := by
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, ∀ᶠ b in atTop, ∀ N ≥ H,
      F b N x ≤ G b x + 1 / (n+1 : ℝ) := by
    refine ae_all_iff.mpr fun n => ?_
    obtain ⟨B, hB⟩ := eventually_atTop.mp (h (1 / (n+1 : ℝ)) (by positivity))
    have hset : ∀ᵐ x ∂μ, ∀ b ≥ B, ∀ N ≥ H, F b N x ≤ G b x + 1 / (n+1 : ℝ) :=
      ae_all_iff.mpr fun b => ae_all_iff.mpr fun hb =>
        ae_all_iff.mpr fun N => ae_all_iff.mpr fun hN => hB b hb N hN
    exact hset.mono fun _ hx => eventually_atTop.mpr ⟨B, hx⟩
  filter_upwards [hall] with x hx
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [hx n] with b hb
  exact fun N hN => (hb N hN).trans (by gcongr)

/-- On one conull set, every sufficiently long input is dominated after applying
P by the same fixed rectangular tail, up to an arbitrarily small insertion error.
The multiplicative constant is independent of the tail threshold. -/
theorem ShapeAverages.tail_domination (hP : ShapeAverages μ J P)
    (hJ : ∀ T ∈ J, Measurable T) (he : ∀ N, Measurable (e N))
    (hen : ∀ N x, 0 ≤ e N x) {D : ℝ} (hD : 0 < D) (hb : ∀ N x, |e N x| ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ x ∂μ, ∀ H : ℕ, 0 < H → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ b in atTop, ∀ N ≥ H, |P b (e N) x| ≤ K * P b (shapeTail J e H) x + ε := by
  obtain ⟨q, hq, hi⟩ := hP.insert hJ
  let K := ((J.map q).prod : ℝ)
  have hk : 0 < K := shape_prod_pos q hq
  let I := J.map fun T => T^[q T]
  have hI : ∀ S ∈ I, Measurable S := by
    intro S hS
    obtain ⟨T, ht, rfl⟩ := List.mem_map.mp hS
    exact (hJ T ht).iterate _
  refine ⟨K, hk, ae_all_iff.mpr fun H => ae_all_iff.mpr fun hH => ?_⟩
  have ht : ShapeBounded (shapeTail J e H) :=
    ⟨shape_tail_meas hJ he H, D, shape_tail_abs hD.le hb hen J H⟩
  refine shape_ae_estimate (F := fun b N x => |P b (e N) x|)
    (G := fun b x => K * P b (shapeTail J e H) x) (H := H) ?_
  intro ε hε
  filter_upwards [hi H hH D hD ε hε] with b hbi
  intro N hN
  let ms := List.replicate J.length H
  have hQ : ShapeBounded (Q I ms (e N)) :=
    ⟨shape_Q_meas hI (he N) ms, D, shape_Q_abs hD.le (hb N) I ms⟩
  have hdom : ∀ x, Q I ms (e N) x ≤ K * shapeTail J e H x :=
    fun x => (shape_power_domination q hq H (hen N) x).trans
      (mul_le_mul_of_nonneg_left (shape_le_tail hD.le hb hN (shape_sides q hq H) x) hk.le)
  filter_upwards [hbi _ (he N) (hb N), shape_mono hP b hQ (ht.mul K) hdom,
    hP.smul b K _ ht, hP.positive b _ ⟨he N, D, hb N⟩ (hen N)] with x hx hy hz hn
  rw [abs_of_nonneg hn]
  have hdiff : -ε ≤ P b (Q I ms (e N)) x - P b (e N) x := (abs_le.mp hx).1
  rw [hz] at hy
  linarith only [hdiff, hy]

/-- Transfer of joint convergence to a change of spatial averages (§4.3).
The ordered product in Q allows the proof to use just measurability of the
directions, with no reordering, invertibility or commutation argument. -/
theorem shape_of_joint_atTop [IsFiniteMeasure μ] (hP : ShapeAverages μ J P)
    (hJ : ∀ T ∈ J, Measurable T)
    {e : ℕ → X → ℝ} (he : ∀ N, Measurable (e N))
    (hen : ∀ N x, 0 ≤ e N x) (heb : ∃ D : ℝ, ∀ N x, e N x ≤ D)
    (hj : ∀ᵐ x ∂μ, Joint J.length (fun N ms => Q J ms (e N) x)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∃ B : ι, ∀ N ≥ R, ∀ b ≥ B, |P b (e N) x| < ε := by
  obtain ⟨C, hC⟩ := heb
  let D := max C 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb : ∀ N x, |e N x| ≤ D := by
    intro N x
    rw [abs_of_nonneg (hen N x)]
    exact (hC N x).trans (le_max_left _ _)
  obtain ⟨K, hk, hdom⟩ := hP.tail_domination hJ he hen hD hb
  let f (i : ℕ) := shapeTail J e (i+1)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 0) := by
    filter_upwards [hj] with x hx
    exact (shape_tail_tendsto hD.le hb hen hx).comp (tendsto_add_atTop_nat 1)
  have hs := shape_small hP (f := f) (fun i => shape_tail_meas hJ he (i+1))
    (fun i => shape_tail_nonneg hD.le hb hen J (i+1))
    (fun i => shape_tail_abs hD.le hb hen J (i+1)) ht
  filter_upwards [hdom, hs] with x hx hx'
  intro ε hε
  obtain ⟨i, hi⟩ := hx' _ (div_pos (half_pos hε) hk)
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((hx (i+1) (Nat.succ_pos i) _ (half_pos hε)).and hi)
  refine ⟨i+1, B, fun N hN b hbb => ?_⟩
  obtain ⟨hmain, hsmall⟩ := hB b hbb
  have hlt : K * P b (shapeTail J e (i+1)) x < ε / 2 := (lt_div_iff₀' hk).mp hsmall
  exact (hmain N hN).trans_lt ((add_lt_add_left hlt _).trans_eq (add_halves ε))

end Countable

/-- The several-side-length version of §4.3. All the side lengths and N tend
independently to infinity. A single threshold suffices for all of them. -/
theorem shape_of_joint_sides [IsFiniteMeasure μ] {κ : Type*} [Fintype κ]
    {P : (κ → ℕ) → (X → ℝ) → X → ℝ} (hP : ShapeAverages μ J P)
    (hJ : ∀ T ∈ J, Measurable T)
    {e : ℕ → X → ℝ} (he : ∀ N, Measurable (e N))
    (hen : ∀ N x, 0 ≤ e N x) (heb : ∃ D : ℝ, ∀ N x, e N x ≤ D)
    (hj : ∀ᵐ x ∂μ, Joint J.length (fun N ms => Q J ms (e N) x)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ N ≥ R, ∀ b : κ → ℕ, (∀ i, R ≤ b i) →
      |P b (e N) x| < ε := by
  filter_upwards [shape_of_joint_atTop hP hJ he hen heb hj] with x hx
  intro ε hε
  obtain ⟨R, B, h⟩ := hx ε hε
  refine ⟨max R (Finset.univ.sup B), fun N hN b hb => h N ((le_max_left _ _).trans hN) b ?_⟩
  exact fun i => (Finset.le_sup (f := B) (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans (hb i))

/-- Change of shape with a single natural parameter and measurable directions. -/
theorem shape_of_joint_measurable [IsFiniteMeasure μ]
    {P : ℕ → (X → ℝ) → X → ℝ} (hP : ShapeAverages μ J P)
    (hJ : ∀ T ∈ J, Measurable T)
    {e : ℕ → X → ℝ} (he : ∀ N, Measurable (e N))
    (hen : ∀ N x, 0 ≤ e N x) (heb : ∃ D : ℝ, ∀ N x, e N x ≤ D)
    (hj : ∀ᵐ x ∂μ, Joint J.length (fun N ms => Q J ms (e N) x)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ N ≥ R, ∀ b ≥ R, |P b (e N) x| < ε := by
  filter_upwards [shape_of_joint_atTop hP hJ he hen heb hj] with x hx
  intro ε hε
  obtain ⟨R, B, h⟩ := hx ε hε
  exact ⟨max R B, fun N hN b hb =>
    h N ((le_max_left _ _).trans hN) b ((le_max_right _ _).trans hb)⟩

/-- The §4.3 shape change for measure-preserving directions. In particular this
applies to a pairwise commuting list, allowing repetitions and the empty list. -/
theorem shape_of_joint [IsFiniteMeasure μ]
    {P : ℕ → (X → ℝ) → X → ℝ} (hP : ShapeAverages μ J P)
    (hJ : ∀ T ∈ J, MeasurePreserving T μ μ)
    {e : ℕ → X → ℝ} (he : ∀ N, Measurable (e N))
    (hen : ∀ N x, 0 ≤ e N x) (heb : ∃ D : ℝ, ∀ N x, e N x ≤ D)
    (hj : ∀ᵐ x ∂μ, Joint J.length (fun N ms => Q J ms (e N) x)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ N ≥ R, ∀ b ≥ R, |P b (e N) x| < ε :=
  shape_of_joint_measurable hP (fun T hT => (hJ T hT).measurable) he hen heb hj

/-! ### The rectangle example in §4.3

For a signed word in commuting generators the error is at most the sum of
2 / M over its letters, with the side M of each letter. Repeated generators
may use different sides. This verifies the uniform invariance field directly.
-/

section Boundary

omit [MeasurableSpace X]

private theorem shape_Q_sub (G : List (X → X)) (ms : List ℕ) (g h : X → ℝ) (x : X) :
    Q G ms (fun y => g y - h y) x = Q G ms g x - Q G ms h x := by
  induction G generalizing ms x with
  | nil => rfl
  | cons S Ss ih =>
    cases ms with
    | nil => rfl
    | cons M Ms => simp only [Q, avg, ih, Finset.sum_sub_distrib, mul_sub]

private theorem shape_Q_comp {G : List (X → X)} {T : X → X}
    (hc : ∀ S ∈ G, Function.Commute T S) (ms : List ℕ) (g : X → ℝ) (x : X) :
    Q G ms (fun y => g (T y)) x = Q G ms g (T x) := by
  induction G generalizing ms x with
  | nil => rfl
  | cons S Ss ih =>
    cases ms with
    | nil => rfl
    | cons M Ms =>
      simp only [Q, avg]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih (fun U hU => hc U (List.mem_cons_of_mem _ hU)),
        (hc S List.mem_cons_self).iterate_right (i+1) x]

private theorem shape_boundary_avg (S : X → X) (M : ℕ) (g : X → ℝ)
    (hg : ∀ y, |g y| ≤ 1) (x : X) :
    |avg S M (fun y => g (S y)) x - avg S M g x| ≤ 2 / M := by
  let f (i : ℕ) := g (S^[i+1] x)
  have hs : ∀ i : ℕ, g (S (S^[i+1] x)) = f (i+1) := by
    intro i
    exact congrArg g (Function.iterate_succ_apply' S (i+1) x).symm
  have heq : avg S M (fun y => g (S y)) x - avg S M g x = (M : ℝ)⁻¹ * (f M - f 0) := by
    simp only [avg, hs, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_range_sub f M)
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (M : ℝ)⁻¹), ← inv_mul_eq_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_sub _ _).trans ((add_le_add (hg _) (hg _)).trans_eq one_add_one_eq_two)

private def shapeShift (G : List (X → X)) (ms : List ℕ) (T : X → X) (δ : ℝ) : Prop :=
  ∀ g : X → ℝ, (∀ x, |g x| ≤ 1) → ∀ x, |Q G ms (fun y => g (T y)) x - Q G ms g x| ≤ δ

private theorem shape_shift_generator {G : List (X → X)} {ms : List ℕ}
    (hc : ∀ S ∈ G, ∀ T ∈ G, Function.Commute S T)
    {S : X → X} {M : ℕ} (hm : (S, M) ∈ G.zip ms) : shapeShift G ms S (2 / M) := by
  induction G generalizing ms with
  | nil => simp at hm
  | cons T Ts ih =>
    cases ms with
    | nil => simp at hm
    | cons N Ns =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · intro g hg x
        have hcomm : ∀ U ∈ Ts, Function.Commute S U :=
          fun U hU => hc S List.mem_cons_self U (List.mem_cons_of_mem _ hU)
        rw [Q, Q, show Q Ts Ns (fun y => g (S y)) = (fun y => Q Ts Ns g (S y)) from
          funext (shape_Q_comp hcomm Ns g)]
        exact shape_boundary_avg _ _ _ (shape_Q_abs zero_le_one hg Ts Ns) x
      · have htail := ih (fun U hU V hV => hc U (List.mem_cons_of_mem _ hU)
          V (List.mem_cons_of_mem _ hV)) hm
        intro g hg x
        simp only [Q, avg, ← mul_sub, ← Finset.sum_sub_distrib]
        exact shape_mean_abs (by positivity) (fun _ _ => htail g hg _)

private theorem shape_shift_inv {G : List (X → X)} {ms : List ℕ} {u : Equiv.Perm X} {δ : ℝ}
    (h : shapeShift G ms u δ) : shapeShift G ms (u⁻¹ : Equiv.Perm X) δ := by
  intro g hg x
  have hi := h (fun y => g (u⁻¹ y)) (fun _ => hg _) x
  have hu (y : X) : u⁻¹ (u y) = y := u.symm_apply_apply y
  simpa only [hu, abs_sub_comm] using hi

private theorem shape_shift_mul {G : List (X → X)} {ms : List ℕ} {u v : Equiv.Perm X}
    {δ η : ℝ} (hu : shapeShift G ms u δ) (hv : shapeShift G ms v η) :
    shapeShift G ms (u * v) (δ + η) := by
  intro g hg x
  rw [add_comm]
  exact (abs_sub_le _ (Q G ms (fun y => g (u y)) x) _).trans
    (add_le_add (hv (fun y => g (u y)) (fun _ => hg _) x) (hu g hg x))

/-- Each letter of the word comes with the length of its side and may be
a generator or its inverse. Writing an exponent as repeated letters yields
the bound by twice the sum of absolute exponents divided by their sides. -/
theorem shape_word_bound {G : List (X → X)} {ms : List ℕ}
    (hc : ∀ S ∈ G, ∀ T ∈ G, Function.Commute S T)
    (w : List (Equiv.Perm X × ℕ))
    (hw : ∀ p ∈ w, ((p.1 : X → X), p.2) ∈ G.zip ms ∨
      (⇑(p.1⁻¹ : Equiv.Perm X), p.2) ∈ G.zip ms)
    (g : X → ℝ) (hg : ∀ x, |g x| ≤ 1) (x : X) :
    |Q G ms (fun y => g ((w.map Prod.fst).prod y) - g y) x| ≤
      (w.map fun p => 2 / (p.2 : ℝ)).sum := by
  rw [shape_Q_sub]
  suffices h : shapeShift G ms (w.map Prod.fst).prod (w.map fun p => 2 / (p.2 : ℝ)).sum from
    h g hg x
  induction w with
  | nil => intro f _ z; simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine shape_shift_mul ?_ (ih fun u hu => hw u (List.mem_cons_of_mem _ hu))
    rcases hw p List.mem_cons_self with hp | hp
    · exact shape_shift_generator hc hp
    · simpa only [inv_inv] using shape_shift_inv (u := p.1⁻¹) (shape_shift_generator hc hp)

private theorem shape_zip_side {G : List (X → X)} {ms : List ℕ} {R : ℕ}
    (hm : Sides G.length R ms) {S : X → X} (hs : S ∈ G) :
    ∃ M ≥ R, (S, M) ∈ G.zip ms := by
  induction G generalizing ms with
  | nil => simp at hs
  | cons T Ts ih =>
    cases ms with
    | nil => simp [Sides] at hm
    | cons M Ms =>
      rw [List.zip_cons_cons]
      rcases List.mem_cons.mp hs with rfl | ht
      · exact ⟨M, hm.2 M List.mem_cons_self, List.mem_cons_self⟩
      · have hm' : Sides Ts.length R Ms :=
          ⟨Nat.succ.inj hm.1, fun m h => hm.2 m (List.mem_cons_of_mem _ h)⟩
        obtain ⟨m, hr, hh⟩ := ih hm' ht
        exact ⟨m, hr, List.mem_cons_of_mem _ hh⟩

private theorem shape_shift_closure {G : List (X → X)}
    (hc : ∀ S ∈ G, ∀ T ∈ G, Function.Commute S T) {ms : ι → List ℕ}
    (hm : ∀ R, ∀ᶠ b in atTop, Sides G.length R (ms b))
    {u : Equiv.Perm X} (hu : u ∈ Subgroup.closure {v : Equiv.Perm X | (v : X → X) ∈ G}) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, shapeShift G (ms b) u ε := by
  induction hu using Subgroup.closure_induction with
  | mem v hv =>
    intro ε hε
    obtain ⟨R, hR⟩ := exists_nat_gt (2 / ε)
    filter_upwards [hm R] with b hb
    obtain ⟨M, hM, hp⟩ := shape_zip_side hb (S := v) hv
    have hlt : 2 / ε < (M : ℝ) := hR.trans_le (by exact_mod_cast hM)
    have hpos : 0 < (M : ℝ) := lt_trans (by positivity) hlt
    have hcost : 2 / (M : ℝ) < ε := (div_lt_iff₀ hpos).mpr ((div_lt_iff₀' hε).mp hlt)
    exact fun g hg x => (shape_shift_generator hc hp g hg x).trans hcost.le
  | one => exact fun ε hε => .of_forall fun b g _ x => by simp [hε.le]
  | mul u v _ _ ihu ihv =>
    intro ε hε
    filter_upwards [ihu _ (half_pos hε), ihv _ (half_pos hε)] with b ha hb
    simpa only [add_halves] using shape_shift_mul (u := u) (v := v) ha hb
  | inv u _ ihu =>
    intro ε hε
    filter_upwards [ihu ε hε] with b hb using shape_shift_inv (u := u) hb

end Boundary

/-- The uniform invariance field of ShapeAverages for rectangles whose commuting
generators generate a subgroup containing a positive power of every T in J.
The lengths may follow any family tending to infinity in all coordinates. -/
theorem shape_rect_invariant (μ : Measure X) {G : List (X → X)}
    (hc : ∀ S ∈ G, ∀ T ∈ G, Function.Commute S T) {ms : ι → List ℕ}
    (hm : ∀ R, ∀ᶠ b in atTop, Sides G.length R (ms b))
    (hp : ∀ T ∈ J, ∃ q : ℕ, 0 < q ∧ ∃ u : Equiv.Perm X, T^[q] = (u : X → X) ∧
      u ∈ Subgroup.closure {v : Equiv.Perm X | (v : X → X) ∈ G}) :
    ∀ T ∈ J, ∃ q : ℕ, 0 < q ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ b in atTop, ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
        ∀ᵐ x ∂μ, |Q G (ms b) (fun y => g (T^[q] y) - g y) x| ≤ ε := by
  intro T hT
  obtain ⟨q, hq, u, heq, hu⟩ := hp T hT
  refine ⟨q, hq, fun ε hε => ?_⟩
  filter_upwards [shape_shift_closure hc hm hu ε hε] with b hb
  intro g _ hg
  refine ae_of_all μ fun x => ?_
  rw [heq, shape_Q_sub]
  exact hb g hg x

/-! ### Building the rectangular operators -/

omit [MeasurableSpace X] in
private theorem shape_Q_add (G : List (X → X)) (ms : List ℕ) (g h : X → ℝ) (x : X) :
    Q G ms (fun y => g y + h y) x = Q G ms g x + Q G ms h x := by
  induction G generalizing ms x with
  | nil => rfl
  | cons S Ss ih =>
    cases ms with
    | nil => rfl
    | cons M Ms => simp only [Q, avg, ih, Finset.sum_add_distrib, mul_add]

omit [MeasurableSpace X] in
private theorem shape_Q_smul (G : List (X → X)) (ms : List ℕ) (c : ℝ) (g : X → ℝ) (x : X) :
    Q G ms (fun y => c * g y) x = c * Q G ms g x := by
  induction G generalizing ms x with
  | nil => rfl
  | cons S Ss ih =>
    cases ms with
    | nil => rfl
    | cons M Ms =>
      simp only [Q, avg, ih, ← Finset.mul_sum]
      rw [mul_left_comm]

private theorem shape_Q_congr {G : List (X → X)} (hG : ∀ S ∈ G, MeasurePreserving S μ μ)
    (ms : List ℕ) {g h : X → ℝ} (heq : g =ᵐ[μ] h) : Q G ms g =ᵐ[μ] Q G ms h := by
  induction G generalizing ms with
  | nil => exact heq
  | cons S Ss ih =>
    cases ms with
    | nil => exact heq
    | cons M Ms =>
      have ht := ih (fun T ht => hG T (List.mem_cons_of_mem _ ht)) Ms
      have hall : ∀ᵐ x ∂μ, ∀ i : ℕ, Q Ss Ms g (S^[i] x) = Q Ss Ms h (S^[i] x) :=
        ae_all_iff.mpr fun i =>
          ((hG S List.mem_cons_self).iterate i).quasiMeasurePreserving.ae_eq_comp ht
      filter_upwards [hall] with x hx
      simp only [Q, avg, hx]

private theorem shape_avg_integral [IsFiniteMeasure μ] {S : X → X}
    (hs : MeasurePreserving S μ μ) {M : ℕ} (hM : 1 ≤ M) {g : X → ℝ}
    (hg : ShapeBounded g) : (∫ x, avg S M g x ∂μ) = ∫ x, g x ∂μ := by
  obtain ⟨mg, D, bg⟩ := hg
  have hi : Integrable g μ := by
    refine Integrable.of_bound mg.aestronglyMeasurable D (ae_of_all μ fun x => ?_)
    simpa only [Real.norm_eq_abs] using bg x
  have heq (i : ℕ) : (∫ x, g (S^[i+1] x) ∂μ) = ∫ x, g x ∂μ := by
    have hp := hs.iterate (i+1)
    rw [← integral_map hp.measurable.aemeasurable mg.aestronglyMeasurable, hp.map_eq]
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  unfold avg
  rw [integral_const_mul, integral_finsetSum _ (f := fun i x => g (S^[i+1] x))
    (fun i _ => (hs.iterate (i+1)).integrable_comp_of_integrable hi)]
  simp only [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hm]

private theorem shape_Q_integral [IsFiniteMeasure μ] {G : List (X → X)}
    (hG : ∀ S ∈ G, MeasurePreserving S μ μ) {ms : List ℕ} (hm : Sides G.length 1 ms)
    {g : X → ℝ} (hg : ShapeBounded g) : (∫ x, Q G ms g x ∂μ) = ∫ x, g x ∂μ := by
  induction G generalizing ms with
  | nil => rfl
  | cons S Ss ih =>
    cases ms with
    | nil => rfl
    | cons M Ms =>
      have ht : ∀ T ∈ Ss, MeasurePreserving T μ μ :=
        fun T ht => hG T (List.mem_cons_of_mem _ ht)
      have hms : Sides Ss.length 1 Ms :=
        ⟨Nat.succ.inj hm.1, fun m h => hm.2 m (List.mem_cons_of_mem _ h)⟩
      have hb : ShapeBounded (Q Ss Ms g) := by
        obtain ⟨D, hd⟩ := hg.2
        refine ⟨shape_Q_meas (fun T hT => (ht T hT).measurable) hg.1 Ms, max D 0, ?_⟩
        exact shape_Q_abs (le_max_right _ _) (fun x => (hd x).trans (le_max_left _ _)) Ss Ms
      exact (shape_avg_integral (hG S List.mem_cons_self) (hm.2 M List.mem_cons_self) hb).trans
        (ih ht hms)

/-- For rectangles of positive lengths, the only operator hypothesis needed
in addition to the generator and side conditions is fixed-input convergence.
This is the hypothesis supplied by the second assertion of Lemma 2. -/
theorem ShapeAverages.of_rectangles [IsFiniteMeasure μ] {G : List (X → X)}
    (hG : ∀ S ∈ G, MeasurePreserving S μ μ)
    (hc : ∀ S ∈ G, ∀ T ∈ G, Function.Commute S T) {ms : ι → List ℕ}
    (hpos : ∀ b, Sides G.length 1 (ms b))
    (hm : ∀ R, ∀ᶠ b in atTop, Sides G.length R (ms b))
    (hp : ∀ T ∈ J, ∃ q : ℕ, 0 < q ∧ ∃ u : Equiv.Perm X, T^[q] = (u : X → X) ∧
      u ∈ Subgroup.closure {v : Equiv.Perm X | (v : X → X) ∈ G})
    (hfix : ∀ g, ShapeBounded g →
      ∀ᵐ x ∂μ, ∃ l : ℝ, Tendsto (fun b => Q G (ms b) g x) atTop (𝓝 l)) :
    ShapeAverages μ J (fun b => Q G (ms b)) where
  measurable b _ hg := shape_Q_meas (fun T hT => (hG T hT).measurable) hg.1 (ms b)
  contract b _ _ _ hd := ae_of_all μ fun x =>
    shape_Q_abs ((abs_nonneg _).trans (hd x)) hd G (ms b) x
  positive b _ _ hn := ae_of_all μ (shape_Q_nonneg hn G (ms b))
  add b g h _ _ := ae_of_all μ (shape_Q_add G (ms b) g h)
  smul b c g _ := ae_of_all μ (shape_Q_smul G (ms b) c g)
  congr b _ _ _ _ heq := shape_Q_congr hG (ms b) heq
  integral b _ hg := shape_Q_integral hG (hpos b) hg
  fixed := hfix
  invariant := shape_rect_invariant μ hc hm hp

end Spatial
