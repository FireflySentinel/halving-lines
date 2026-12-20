module

public import Halving.Defs
public import Halving.Lower
public import Halving.Reduction
public import Halving.Exponent
public import Halving.Fekete
public import Halving.Core

@[expose] public section

namespace Halving

open Filter Topology

theorem Proof.h_upper (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (h n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
  set ε : ℝ := δ / (2 + δ) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one (by positivity)]; linarith
  obtain ⟨C, hC, hCb⟩ := A_bound_of_core core ε hε0
  set γ : ℝ := 1 + δ / 2 with hγ
  have hγ0 : 0 < γ := by positivity
  have haγ : (1 - ε) * γ = 1 := by
    rw [hε, hγ]; field_simp; ring

  have key : ∀ S : Finset Pt, NoThreeCollinear S → 0 < S.card →
      ((halvingLines S).card : ℝ) ≤ (C * (S.card : ℝ)) ^ γ := by
    intro S hS hn
    by_cases hX : (halvingLines S).card = 0
    · rw [hX]
      simp only [Nat.cast_zero]
      exact Real.rpow_nonneg (by positivity) _
    · have hX1 : 1 ≤ (halvingLines S).card := Nat.one_le_iff_ne_zero.2 hX
      have hmem := inv_card_mem_AValues hS hX
      have hle : (1 : ℝ) / S.card ≤ A (halvingLines S).card :=
        le_csSup (AValues_bddAbove hX1) hmem
      have hb := hCb _ hX1
      have hX0 : (0 : ℝ) < ((halvingLines S).card : ℝ) := by exact_mod_cast hX1
      have hn0 : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hn
      set P : ℝ := ((halvingLines S).card : ℝ) ^ (1 - ε) with hP
      have hP0 : 0 < P := Real.rpow_pos_of_pos hX0 _
      have hneg : ((halvingLines S).card : ℝ) ^ (-(1 - ε)) = P⁻¹ := by
        rw [hP, Real.rpow_neg hX0.le]
      rw [hneg] at hb
      have h1 : (1 : ℝ) / S.card ≤ C * P⁻¹ := hle.trans hb
      have h2 : P ≤ C * (S.card : ℝ) := by
        have h3 : P * (1 / (S.card : ℝ)) ≤ P * (C * P⁻¹) :=
          mul_le_mul_of_nonneg_left h1 hP0.le
        have h4 : P * (C * P⁻¹) = C := by field_simp
        rw [h4] at h3
        have h5 : P / (S.card : ℝ) ≤ C := by simpa [div_eq_mul_inv] using h3
        rw [div_le_iff₀ hn0] at h5
        linarith
      calc ((halvingLines S).card : ℝ)
          = P ^ γ := by
            rw [hP, ← Real.rpow_mul hX0.le, haγ, Real.rpow_one]
        _ ≤ (C * (S.card : ℝ)) ^ γ := Real.rpow_le_rpow hP0.le h2 hγ0.le

  refine ⟨⌈(C ^ γ) ^ (2 / δ)⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnN : (C ^ γ) ^ (2 / δ) ≤ (n : ℝ) := by
    have : ((⌈(C ^ γ) ^ (2 / δ)⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
    exact (Nat.le_ceil _).trans this

  have hnδ : C ^ γ ≤ (n : ℝ) ^ (δ / 2) := by
    have h1 : ((C ^ γ) ^ (2 / δ)) ^ (δ / 2) ≤ (n : ℝ) ^ (δ / 2) :=
      Real.rpow_le_rpow (by positivity) hnN (by positivity)
    have h2 : ((C ^ γ) ^ (2 / δ)) ^ (δ / 2) = C ^ γ := by
      rw [← Real.rpow_mul (by positivity)]
      have : 2 / δ * (δ / 2) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rwa [h2] at h1

  have hbound : ∀ S : Finset Pt, S.card = n → NoThreeCollinear S →
      ((halvingLines S).card : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
    intro S hSn hS
    have hk := key S hS (by omega)
    rw [hSn] at hk
    refine hk.trans ?_
    rw [Real.mul_rpow hC.le hn0.le]
    have h1 : (n : ℝ) ^ (1 + δ) = (n : ℝ) ^ γ * (n : ℝ) ^ (δ / 2) := by
      rw [← Real.rpow_add hn0, hγ]
      congr 1; ring
    rw [h1, mul_comm (C ^ γ)]
    exact mul_le_mul_of_nonneg_left hnδ (Real.rpow_nonneg hn0.le γ)

  have hM : h n ≤ ⌊(n : ℝ) ^ (1 + δ)⌋₊ := by
    unfold h
    apply csSup_le'
    rintro k ⟨S, hSn, hS, rfl⟩
    exact Nat.le_floor (hbound S hSn hS)
  calc (h n : ℝ) ≤ ((⌊(n : ℝ) ^ (1 + δ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hM
    _ ≤ (n : ℝ) ^ (1 + δ) := Nat.floor_le (by positivity)

theorem Proof.h_exponent :
    Tendsto (fun k : ℕ => Real.log (h (2 * k)) / Real.log (2 * k)) atTop (𝓝 1) := by

  have hlow : ∀ k : ℕ, k ≤ h (2 * k) := by
    intro k
    have := Proof.h_lower (2 * k) (even_two_mul k)
    simpa using this

  have hg : Tendsto (fun k : ℕ => Real.log k / Real.log (2 * k)) atTop (𝓝 1) := by
    have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlog2 : Tendsto (fun k : ℕ => Real.log 2 + Real.log k) atTop atTop :=
      tendsto_atTop_add_const_left _ _ hlog
    have h0 : Tendsto (fun k : ℕ => Real.log 2 / (Real.log 2 + Real.log k)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds hlog2
    have h1 : Tendsto (fun k : ℕ => 1 - Real.log 2 / (Real.log 2 + Real.log k)) atTop
        (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hlk : 0 < Real.log k + Real.log 2 := by
      have : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    rw [Real.log_mul (by norm_num) hk0.ne']
    have : Real.log 2 + Real.log k ≠ 0 := by linarith
    field_simp
    ring
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [hg.eventually (lt_mem_nhds ha), eventually_ge_atTop 1] with k hk hk1
    refine hk.trans_le ?_
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hpos : 0 < Real.log (2 * (k : ℝ)) := by
      apply Real.log_pos
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    apply div_le_div_of_nonneg_right _ hpos.le
    apply Real.log_le_log hk0
    exact_mod_cast hlow k
  · obtain ⟨N₀, hN₀⟩ := Proof.h_upper ((b - 1) / 2) (by linarith)
    filter_upwards [eventually_ge_atTop (N₀ + 1)] with k hk
    have hk1 : 1 ≤ k := by omega
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h2k : (1 : ℝ) < 2 * k := by linarith
    have hpos : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos h2k
    have hhk : (0 : ℝ) < h (2 * k) := by
      have : (1 : ℝ) ≤ h (2 * k) := by exact_mod_cast hk1.trans (hlow k)
      linarith
    have hup := hN₀ (2 * k) (by omega)
    push_cast at hup
    have hlog : Real.log (h (2 * k)) ≤ (1 + (b - 1) / 2) * Real.log (2 * (k : ℝ)) := by
      calc Real.log (h (2 * k)) ≤ Real.log ((2 * (k : ℝ)) ^ (1 + (b - 1) / 2)) :=
            Real.log_le_log hhk hup
        _ = (1 + (b - 1) / 2) * Real.log (2 * (k : ℝ)) := Real.log_rpow (by linarith) _
    rw [div_lt_iff₀ hpos]
    nlinarith

theorem Proof.h_littleO (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => (h n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  have hp : 0 < ε / 2 := by positivity
  obtain ⟨N, hN⟩ := Proof.h_upper _ hp
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have ht := (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hc), eventually_ge_atTop N,
    eventually_ge_atTop 1] with n hnc hn hn1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hsmall : (n : ℝ) ^ (-(ε / 2)) < c := hnc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hn0.le _)]
  refine (hN n hn).trans ?_
  rw [show 1 + ε / 2 = -(ε / 2) + (1 + ε) by ring, Real.rpow_add hn0]
  exact mul_le_mul_of_nonneg_right hsmall.le (Real.rpow_nonneg hn0.le _)

end Halving
