-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spatial.Representative

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Spatial
variable {X : Type*} [MeasurableSpace X]

theorem holder_l1 {μ : Measure X} [IsProbabilityMeasure μ] {a : List (Slot X)}
    (ha : ∀ n, Measurable (A a n))
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ l : X → ℂ, MemLp l 1 μ ∧
      ∀ᶠ n in atTop, eLpNorm (fun x => A a n x - l x) 1 μ ≤ ε) :
    ∃ L, NormLimit μ 1 a L := by
  have _ := ha
  have hinv : ∀ {δ : ℝ}, 0 < δ → ∃ N : ℕ, ∀ m ≥ N, 1 / ((m : ℝ) + 1) < δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun m hm => ?_⟩
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hmpos]
    have hmN : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
    have hlt : 1 < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (by linarith)
    rwa [mul_comm]
  have hex : ∀ k : ℕ, ∃ l : X → ℂ, MemLp l 1 μ ∧
      ∀ᶠ n in atTop,
        eLpNorm (fun x => A a n x - l x) 1 μ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    fun k => h (ENNReal.ofReal (1 / ((k : ℝ) + 1))) (ENNReal.ofReal_pos.mpr (by positivity))
  choose l hl using hex
  let u : ℕ → Lp ℂ 1 μ := fun k => (hl k).1.toLp (l k)
  have hu_ae : ∀ k, (⇑(u k) : X → ℂ) =ᵐ[μ] l k := fun k => (hl k).1.coeFn_toLp
  have hdist : ∀ j k : ℕ, dist (u j) (u k) ≤ 1 / ((j : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by
    intro j k
    obtain ⟨n, hnj, hnk⟩ := ((hl j).2.and (hl k).2).exists
    have hsub_ae : (⇑(u j - u k) : X → ℂ) =ᵐ[μ] fun x => l j x - l k x := by
      filter_upwards [Lp.coeFn_sub (u j) (u k), hu_ae j, hu_ae k] with x hx hjx hkx
      simpa [Pi.sub_apply, hjx, hkx] using hx
    have heq : (fun x => l j x - l k x) =
        (-(fun x => A a n x - l j x)) + (fun x => A a n x - l k x) := by
      ext x
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    have hle : eLpNorm (fun x => l j x - l k x) 1 μ ≤
        ENNReal.ofReal (1 / ((j : ℝ) + 1) + 1 / ((k : ℝ) + 1)) :=
      calc eLpNorm (fun x => l j x - l k x) 1 μ
          = eLpNorm ((-(fun x => A a n x - l j x)) + (fun x => A a n x - l k x)) 1 μ := by
            rw [heq]
        _ ≤ eLpNorm (-(fun x => A a n x - l j x)) 1 μ +
              eLpNorm (fun x => A a n x - l k x) 1 μ :=
            eLpNorm_add_le le_rfl
        _ = eLpNorm (fun x => A a n x - l j x) 1 μ +
              eLpNorm (fun x => A a n x - l k x) 1 μ := by
            rw [eLpNorm_neg]
        _ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
            add_le_add hnj hnk
        _ = ENNReal.ofReal (1 / ((j : ℝ) + 1) + 1 / ((k : ℝ) + 1)) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hsub_ae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hinv (show (0 : ℝ) < ε / 2 by positivity)
    exact ⟨N, fun j hj k hk => by linarith [hdist j k, hN j hj, hN k hk]⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hu
  obtain ⟨L, hL_meas, hL_ae, hL_mem⟩ := norm_representative v
  have hbound : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, eLpNorm (fun x => A a n x - L x) 1 μ ≤ ENNReal.ofReal (ε / 2) := by
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hv (ε / 4) (by positivity)
    obtain ⟨K₂, hK₂⟩ := hinv (show (0 : ℝ) < ε / 4 by positivity)
    let k := max K₁ K₂
    have hdist_k : ‖u k - v‖ < ε / 4 := by
      simpa [dist_eq_norm] using hK₁ k (le_max_left K₁ K₂)
    have hinv_k : 1 / ((k : ℝ) + 1) < ε / 4 := hK₂ k (le_max_right K₁ K₂)
    have hlk_ae : (⇑(u k - v) : X → ℂ) =ᵐ[μ] fun x => l k x - L x := by
      filter_upwards [Lp.coeFn_sub (u k) v, hu_ae k, hL_ae] with x hx hkx hLx
      simpa [Pi.sub_apply, hkx, hLx] using hx
    have hlk_le : eLpNorm (fun x => l k x - L x) 1 μ ≤ ENNReal.ofReal (ε / 4) := by
      rw [← eLpNorm_congr_ae hlk_ae, ← ENNReal.ofReal_toReal (Lp.memLp (u k - v)).eLpNorm_lt_top.ne,
        ← Lp.norm_def (u k - v)]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hdist_k)
    filter_upwards [(hl k).2] with n hn
    have heq : (fun x => A a n x - L x) =
        (fun x => A a n x - l k x) + (fun x => l k x - L x) := by
      ext x
      simp only [Pi.add_apply]
      ring
    calc eLpNorm (fun x => A a n x - L x) 1 μ
        = eLpNorm ((fun x => A a n x - l k x) + (fun x => l k x - L x)) 1 μ := by rw [heq]
      _ ≤ eLpNorm (fun x => A a n x - l k x) 1 μ + eLpNorm (fun x => l k x - L x) 1 μ :=
          eLpNorm_add_le le_rfl
      _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) + ENNReal.ofReal (ε / 4) :=
          add_le_add hn hlk_le
      _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
          add_le_add (ENNReal.ofReal_le_ofReal (le_of_lt hinv_k)) le_rfl
      _ = ENNReal.ofReal (ε / 4 + ε / 4) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ = ENNReal.ofReal (ε / 2) := by
          congr 1; ring
  have hfin : ∀ᶠ n in atTop, eLpNorm (fun x => A a n x - L x) 1 μ ≠ ⊤ := by
    filter_upwards [hbound 1 one_pos] with n hn
    exact (lt_of_le_of_lt hn ENNReal.ofReal_lt_top).ne
  have hreal : Tendsto (fun n => (eLpNorm (fun x => A a n x - L x) 1 μ).toReal) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hbound ε hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : (eLpNorm (fun x => A a n x - L x) 1 μ).toReal ≤ ε / 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n hn)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    linarith
  have htendsto : Tendsto (fun n => eLpNorm (fun x => A a n x - L x) 1 μ) atTop (𝓝 0) := by
    have h1 : Tendsto (ENNReal.ofReal ∘ fun n => (eLpNorm (fun x => A a n x - L x) 1 μ).toReal)
        atTop (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    refine h1.congr' ?_
    filter_upwards [hfin] with n hn
    rw [Function.comp_apply]
    exact ENNReal.ofReal_toReal hn
  exact ⟨L, hL_meas, hL_mem, htendsto⟩

end Spatial
