-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Defs.Core

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
namespace Spatial

namespace Sharp

/-- The critical radial series for the exponents of the dyadic blocks.
Each cube [n,2n)^d has n^d terms of size at least a fixed multiple of n^(-d).
Such a cube can avoid any prescribed finite set. -/
theorem not_summable_blocks {d : ℕ} (hd : 0 < d) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ¬ Summable (fun h : Fin d → ℕ => c / (((∑ i, h i : ℕ) : ℝ) + k + 1) ^ d) := by
  classical
  intro hs
  let C : ℝ := 2 * d + k + 1
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hs (c / C ^ d) (by positivity)
  let i₀ : Fin d := ⟨0, hd⟩
  let n := s.sup (fun h => h i₀) + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  let t : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => Finset.Ico n (2 * n)
  have hdis : Disjoint t s := by
    refine Finset.disjoint_left.mpr fun h ht hs' => ?_
    have hlo := (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp ht i₀)).1
    have hhi := Finset.le_sup (f := fun h => h i₀) hs'
    exact (Nat.not_succ_le_self _) (hlo.trans hhi)
  have htcard : t.card = n ^ d := by
    unfold t
    rw [Fintype.card_piFinset_const, Nat.card_Ico, show 2 * n - n = n by omega]
  apply (hs t hdis).not_ge
  refine le_trans ?_ (le_abs_self _)
  calc
    c / C ^ d = ∑ _h ∈ t, c / (C * n) ^ d := by
      have hn' : (n : ℝ) ≠ 0 := by positivity
      rw [Finset.sum_const, htcard, nsmul_eq_mul, Nat.cast_pow, mul_pow]
      field_simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun h ht => div_le_div_of_nonneg_left hc.le
        (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
      have hsum : ∑ i, h i ≤ d * (2 * n) := by
        calc
          _ ≤ ∑ _i : Fin d, 2 * n :=
            Finset.sum_le_sum fun i _ => (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp ht i)).2.le
          _ = _ := by simp
      have hb : ∑ i, h i + k + 1 ≤ (2 * d + k + 1) * n := by
        have hk := Nat.mul_le_mul_left k hn
        rw [mul_one] at hk
        rw [add_mul, add_mul, one_mul, mul_comm 2 d, mul_assoc]
        omega
      unfold C
      exact_mod_cast hb

/-- The level n+1 receives the unnormalized weight 2^(-(n+1)) (n+1)^(-d). -/
def weight (d n : ℕ) : ℝ :=
  ((2 : ℝ) ^ (n + 1))⁻¹ * (((n : ℝ) + 1) ^ d)⁻¹

theorem weight_pos (d n : ℕ) : 0 < weight d n := by
  unfold weight
  positivity

/-- One index per site, first recording the block, then the offsets inside it. -/
abbrev Block (d : ℕ) := Σ h : Fin d → ℕ, ∀ i, Fin (2 ^ h i)

theorem block_card {d : ℕ} (h : Fin d → ℕ) :
    Fintype.card (∀ i, Fin (2 ^ h i)) = 2 ^ ∑ i, h i := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_pow_eq_pow_sum]

/-- Summing the mass of just one atom per site already gives infinity.
The fixed k absorbs both the desired multiplier and the minimum side length. -/
theorem block_mass_top {d : ℕ} (hd : 0 < d) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    (∑' b : Block d, ENNReal.ofReal (c * weight d ((∑ i, b.1 i) + k))) = ∞ := by
  rw [tsum_sigma']
  by_contra hfin
  have hs := ENNReal.summable_toReal hfin
  apply not_summable_blocks hd k (c := c / 2 ^ (k + 1)) (by positivity)
  refine hs.congr fun h => ?_
  dsimp only
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, block_card, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg hc.le (weight_pos _ _).le)]
  simp only [weight, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
  rw [add_assoc (∑ i, h i) k 1, pow_add]
  field_simp

/-- Translating every block by the same D keeps the sites distinct. -/
def site {d : ℕ} (D : ℕ) (b : Block d) (i : Fin d) : ℕ :=
  D + (2 ^ b.1 i + (b.2 i).val)

theorem site_ge {d : ℕ} (D : ℕ) (b : Block d) (i : Fin d) : D ≤ site D b i :=
  Nat.le_add_right _ _

private theorem exponent_le {j k : ℕ} (a : Fin (2 ^ j)) (b : Fin (2 ^ k))
    (he : 2 ^ j + a.val = 2 ^ k + b.val) : j ≤ k := by
  by_contra! h
  have hp : 2 ^ (k + 1) ≤ (2 : ℕ) ^ j := Nat.pow_le_pow_right (by decide) h
  rw [pow_succ] at hp
  have := b.isLt
  omega

theorem site_injective {d : ℕ} (D : ℕ) :
    Function.Injective (site (d := d) D) := by
  rintro ⟨h, a⟩ ⟨g, b⟩ he
  have eq (i : Fin d) : 2 ^ h i + (a i).val = 2 ^ g i + (b i).val :=
    Nat.add_left_cancel (congrFun he i)
  have hg : h = g := by
    ext i
    exact le_antisymm (exponent_le (a i) (b i) (eq i))
      (exponent_le (b i) (a i) (eq i).symm)
  subst g
  have hab : a = b := funext fun i => Fin.ext (Nat.add_left_cancel (eq i))
  rw [hab]

def latticeSite {d : ℕ} (D : ℕ) (b : Block d) (i : Fin d) : ℤ := site D b i

theorem latticeSite_injective {d : ℕ} (D : ℕ) :
    Function.Injective (latticeSite (d := d) D) :=
  fun _ _ h => site_injective D (funext fun i => Int.ofNat_inj.mp (congrFun h i))

/-- A uniform shift k of the dyadic level suffices for the threshold throughout
every block, with no restriction on the relative sizes of its sides. -/
theorem site_bound (d B D : ℕ) :
    ∃ k : ℕ, ∀ b : Block d,
      (B : ℝ) * (∏ i, (site D b i : ℝ)) < 2 ^ ((∑ i, b.1 i) + k + 1) := by
  let k := B * (D + 2) ^ d
  refine ⟨k, fun b => ?_⟩
  have hprod : ∏ i, site D b i ≤ (D + 2) ^ d * 2 ^ (∑ i, b.1 i) := by
    calc
      _ ≤ ∏ i, (D + 2) * 2 ^ b.1 i := by
        refine Finset.prod_le_prod fun i _ => ?_
        have ht : 1 ≤ (2 : ℕ) ^ b.1 i := Nat.one_le_two_pow
        have hD := Nat.mul_le_mul_left D ht
        have hj := (b.2 i).isLt
        unfold site
        rw [add_mul]
        omega
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; simp
  have hn : B * (∏ i, site D b i) < 2 ^ ((∑ i, b.1 i) + k + 1) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left B hprod)
    rw [← mul_assoc, add_assoc, pow_add, mul_comm (2 ^ ∑ i, b.1 i)]
    have hk : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    exact Nat.mul_lt_mul_of_pos_right ((Nat.lt_succ_self k).trans hk) (by positivity)
  exact_mod_cast hn

end Sharp
end Spatial
