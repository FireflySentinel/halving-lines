import Halving.Thm2_2.ChoiceInst

/-!
# Proof of Theorem 2.2: the choice of the parameters

See the proof of Theorem 2.2 (the parameters are
chosen in the order `ζ < (1 - dExp) g₀/10`; `C`; `A`; `κ`; `B`; `δ`; `R`; `q`; `K`; `m`, with `κ_x`
and `ε` of Proposition 3.1 chosen with `κ`).  `dExp_eq_one_of`: under the explicit hypotheses
`HGood`, `H_eq6_8` and the statements of `Halving.Thm2_2.Hyp`, `dExp = 1`.  The numerical lemmas are in
`Halving.Thm2_2.ChoiceNum` and `Halving.Thm2_2.ChoiceCases`, the contradiction for the chosen parameters is
`final_step` (`Halving.Thm2_2.ChoiceInst`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical Filter

namespace Halving
namespace Thm2_2

open Finset Process SlopeTree TreeInput Packing

/-- **Theorem 2.2 (`d = 1`)** under the explicit hypotheses `HGood`, `H_eq6_8` and the statements
of `Halving.Thm2_2.Hyp` proved in `Halving/Thm2_2/*.lean`.  The parameters are chosen here; the
contradiction for the chosen parameters is `final_step` (`Halving/Thm2_2/ChoiceInst.lean`). -/
theorem dExp_eq_one_of (hgood : HGood) (hEq6_8 : H_eq6_8) (hTree : TreeModelsStmt) (hdepth : DepthStmt)
    (hsc : SelCountStmt) (hshS : ShortStmt) (hrposS : RposStmt) (hpathsS : PathsStmt)
    (hl55S : L55Stmt) (hnearS : NearStmt) (hevS : EvStmt) : dExp = 1 := by
  by_contra hne
  have hd : dExp < 1 := lt_of_le_of_ne dExp_le_one hne
  have hd12 : 1 / 2 ≤ dExp := half_le_dExp
  have hd0 : 0 < dExp := by linarith only [hd12]
  have hβ0 : 0 < (1 - dExp) := by linarith only [hd]
  have hβ1 : (1 - dExp) ≤ 1 / 2 := by linarith only [hd12]
  have hβ2 : (1 - dExp) ^ 2 ≤ (1 - dExp) / 2 := by nlinarith only [hβ0, hβ1]
  -- the tree models
  obtain ⟨lam0, α, γ, g0, g1, r0, hlam0, hlam01, hα, hγ, hg0, hg1, hα12, hγ1, hr0, M, m1, hM1, hM2,
    hbev, h52ev, hJev, -, φ, hφ, hselA⟩ := hTree hd
  -- constants
  set! ct := min 1 (-Real.logb 2 (1 - lam0)) with hct
  have hct0 : 0 < ct := lt_min one_pos
    (neg_pos.2 (Real.logb_neg one_lt_two (by linarith only [hlam01]) (by linarith only [hlam0])))
  set! Cs := 2 / ct + 4 with hCs
  have hCs0 : 0 < Cs := by positivity
  obtain ⟨c2, hc2, hl55α⟩ := hl55S hd
  obtain ⟨αE, γE, hαE, hαE1, hγE, hGP⟩ := hgood lam0 α γ r0 hlam0 hlam01 hα hγ
  obtain ⟨c3, hc3, hl55q⟩ := hl55α αE hαE hαE1
  obtain ⟨C12, hC12, hpaths⟩ := hpathsS
  set! Cc := max 7 (2 * (1 + dExp) / c3 + 1) with hCc
  have hC7 : 7 ≤ Cc := le_max_left _ _
  have hCc0 : 0 < Cc := by linarith only [hC7]
  have hCbig : 1 ≤ c3 / 2 * Cc - dExp := by
    have h1 : 2 * (1 + dExp) / c3 + 1 ≤ Cc := le_max_right _ _
    have h2 : c3 / 2 * (2 * (1 + dExp) / c3 + 1) = 1 + dExp + c3 / 2 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c3 / 2 by positivity)
    linarith only [h2, h3, hc3]
  set! ζ := (1 - dExp) * (g0 / 2) / 4 with hζ
  set! η1 := min ((1 - dExp) * (g0 / 2) / 12) (1 / 4) with hη1
  set! τ := η1 / 9 with hτ
  have hζ0 : 0 < ζ := by positivity
  have hη10 : 0 < η1 := by positivity
  have hτ0 : 0 < τ := by positivity
  set! Cv' := (1 + 2 / (1 - dExp)) * (1 + 2 * Cs) * (Cc + 1) with hCv'
  have hCv'0 : 0 < Cv' := by positivity
  -- the segment parameters of the tree model and Proposition 3.1
  set! gg := min g1 (1 / 2) with hgg_def
  have hgg0 : 0 < gg := lt_min hg1 (by norm_num)
  have hgg1 : gg < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set! ν := Prop3_1.nu α gg with hν_def
  have hν : 0 < ν := Prop6_2.nu_pos hα (by linarith only [hα12]) hgg0
  set! e := ν / 8 with he_def
  have he0 : 0 < e := by positivity
  obtain ⟨lam, hlam, hlamlt, hselA1⟩ := hselA e he0
  have hlam1 : lam < 1 := by linarith only [hlamlt, hlam01]
  set! Cl := (1 / (-Real.logb 2 (1 - lam)) + 1) * (-Real.logb 2 lam) with hCl_def
  have hCl0 : 0 ≤ Cl := by
    have h1 : 0 < -Real.logb 2 (1 - lam) :=
      neg_pos.2 (Real.logb_neg one_lt_two (by linarith only [hlam1]) (by linarith only [hlam]))
    have h2 : 0 < -Real.logb 2 lam := neg_pos.2 (Real.logb_neg one_lt_two hlam hlam1)
    positivity
  set! e' := ν / (4 * (Cl + 1)) with he'_def
  have he'0 : 0 < e' := by positivity
  obtain ⟨Q, B0A, hselA2⟩ := hselA1 e' he'0
  set! Λ := Prop6_2.lam0Cov Cl e Q + ν + Cc + 1 with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have := Prop6_2.one_le_lam0Cov Cl e Q
    linarith only [this, hν, hCc0]
  -- A, κ, κ_x and the precision of the shifts
  set! θA := τ / (6 * (1 + Cc) * (1 + Cs)) with hθA
  set! θκ := τ * (Cc - 1) / (3 * c3 * Cc * (1 + Cc) * (1 + Cs)) with hθκ
  set! θx := ζ / (36 * (1 + Cc) * (1 + Cs)) with hθx
  have hθA0 : 0 < θA := by positivity
  have hθκ0 : 0 < θκ := by
    have : 0 < Cc - 1 := by linarith only [hC7]
    positivity
  have hθx0 : 0 < θx := by positivity
  obtain ⟨kA, hkA1, hkA⟩ := exists_pow_small hθA0
  obtain ⟨kκ, hkκ1, hkκ⟩ := exists_pow_small hθκ0
  obtain ⟨kx, hkx1, hkx⟩ := exists_pow_small hθx0
  obtain ⟨Jx, hJx⟩ := exists_two_pow_small (show 0 < min θA (min θκ θx) by positivity) 32
  have hJxA : 32 / (2 : ℝ) ^ Jx ≤ θA := hJx.trans (min_le_left _ _)
  have hJxκ : 32 / (2 : ℝ) ^ Jx ≤ θκ := hJx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hJxx : 32 / (2 : ℝ) ^ Jx ≤ θx := hJx.trans ((min_le_right _ _).trans (min_le_right _ _))
  set! A : ℝ := 2 ^ (kA + 1) with hA_def
  have hA4 : 4 ≤ A := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (kA + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hkA1)
  have h2A : 2 / A = 1 / 2 ^ kA := by rw [hA_def, pow_succ]; field_simp
  set! κ : ℝ := 1 / 2 ^ kκ with hκ_def
  set! κx : ℝ := 1 / 2 ^ kx with hκx_def
  have h2le : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ 2 ^ k := fun k hk => by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (h2le kκ hkκ1)
  have hκx0 : 0 < κx := by positivity
  have hκx1 : κx ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (h2le kx hkx1)
  set! ε31 := ζ / (6 * Cc * (1 + Cs)) with hε31
  have hε310 : 0 < ε31 := by positivity
  obtain ⟨B031, hB31⟩ := Prop6_2.exists_P31Concl (κx := κx) (A := A) (Λ := Λ) (ε := ε31) hα hα12 hγ
    hγ1 hr0 hgg0 hgg1 hκx0 (by linarith only [hκx1]) (by linarith only [hA4]) hΛ1 hε310
  obtain ⟨B0c, hB0c⟩ := exists_nat_ge (4 * Cl * ((Q : ℝ) + 2) * (Cl + e) / ν)
  set! B := max (max B0A B031) (B0c + 1) with hB
  have hB1 : 1 ≤ B := le_trans (Nat.le_add_left 1 B0c) (le_max_right _ _)
  have hBc : 4 * Cl * ((Q : ℝ) + 2) * (Cl + e) / ν ≤ B :=
    hB0c.trans (by exact_mod_cast (show B0c ≤ B from le_trans (Nat.le_succ B0c) (le_max_right _ _)))
  obtain ⟨K0A, hselA3⟩ := hselA2 B (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨CB0, K031, hK31⟩ := hB31 B (le_trans (le_max_right _ _) (le_max_left _ _))
  set! CB := max CB0 0 with hCB_def
  have hCB : 0 ≤ CB := le_max_right _ _
  obtain ⟨D0, hD0⟩ := Lemma6_3.hypDisp_of_scale (A := A) (κ := κ) (γ := γE) (Cc := Cc) hγE hκ0
    (by linarith only [hC7])
  -- δ
  set! δ := min (min 1 ν) (min ((1 - dExp) ^ 2 / (48 * (1 + Cs) * Cc)) (min (ct / (8 * c2 * Cc))
    (min (τ * αE * ct / (16 * c3 * Cc * Cv')) (ζ * ν / (18 * Cc * Cv'))))) with hδ_def
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδν : δ ≤ ν := (min_le_left _ _).trans (min_le_right _ _)
  have hδa : δ ≤ (1 - dExp) ^ 2 / (48 * (1 + Cs) * Cc) := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ ct / (8 * c2 * Cc) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδc : δ ≤ τ * αE * ct / (16 * c3 * Cc * Cv') :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδd : δ ≤ ζ * ν / (18 * Cc * Cv') :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCsCcδ : Cs * Cc * δ ≤ (1 - dExp) ^ 2 / 48 := by
    have := mul_le_mul_of_nonneg_left hδa (show 0 ≤ Cs * Cc by positivity)
    have e : Cs * Cc * ((1 - dExp) ^ 2 / (48 * (1 + Cs) * Cc)) = (1 - dExp) ^ 2 / 48 * (Cs / (1 + Cs)) := by
      field_simp
    have h1 : Cs / (1 + Cs) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only []
    have h2 : (1 - dExp) ^ 2 / 48 * (Cs / (1 + Cs)) ≤ (1 - dExp) ^ 2 / 48 := mul_le_of_le_one_right (by positivity) h1
    linarith only [this, e, h2]
  -- R
  obtain ⟨R0, hR0⟩ := exists_nat_ge (12 * Cc * CB * Cs / ζ)
  set! R := R0 + 1 with hR_def
  have hR1 : 1 ≤ R := Nat.le_add_left 1 R0
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hu5 : 2 * Cc * CB * Cs / R ≤ ζ / 6 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 12 * Cc * CB * Cs / ζ ≤ R := by
      calc 12 * Cc * CB * Cs / ζ ≤ R0 := hR0
        _ ≤ R := by exact_mod_cast (show R0 ≤ R from Nat.le_succ R0)
    rw [div_le_iff₀ hζ0] at h1
    linarith only [h1]
  have h2R : (1 : ℝ) < 2 ^ R := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero R0)
  set! ρD := R * δ / (2 ^ R - 1) with hρD
  have hρD0 : 0 < ρD := div_pos (by positivity) (by linarith only [h2R])
  have hρDδ : ρD ≤ δ := by
    rw [hρD, div_le_iff₀ (by linarith only [h2R])]
    have : (R : ℝ) + 1 ≤ 2 ^ R := by
      have := Nat.lt_two_pow_self (n := R)
      exact_mod_cast this
    have h3 := mul_le_mul_of_nonneg_left this hδ0.le
    linarith only [h3]
  -- q
  set! ϑ := min ((1 - dExp) ^ 2 / 48) (min (η1 * ρD / 2) (1 / 8)) with hϑ
  have hϑ0 : 0 < ϑ := by positivity
  have hϑ1 : ϑ ≤ (1 - dExp) ^ 2 / 48 := min_le_left _ _
  have hϑ2 : ϑ ≤ η1 * ρD / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hϑ3 : ϑ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hdϑ : 0 < dExp - ϑ := by linarith only [hϑ3, hd12]
  set! q := 1 / (dExp - ϑ) with hq_def
  have hq1q : 1 / q = dExp - ϑ := by rw [hq_def, one_div_one_div]
  have hq1 : 1 / dExp < q := by
    rw [hq_def]; exact one_div_lt_one_div_of_lt hdϑ (by linarith only [hϑ0])
  have hq2 : q ≤ 1 / dExp + 1 := by
    rw [hq_def, div_le_iff₀ hdϑ]
    have e : (1 / dExp + 1) * (dExp - ϑ) = 1 + dExp - ϑ - ϑ / dExp := by field_simp; ring
    rw [e]
    have : ϑ / dExp ≤ 2 * ϑ := by
      rw [div_le_iff₀ hd0]
      have h4 := mul_nonneg hϑ0.le (show 0 ≤ 2 * dExp - 1 by linarith only [hd12])
      linarith only [h4]
    linarith only [this, hϑ3, hd12]
  have hq0 : 0 < q := lt_trans (by positivity) hq1
  have hp1 : (1 : ℝ) ≤ 1 / dExp := by rw [le_div_iff₀ hd0]; linarith only [hd]
  obtain ⟨Cq, Cv, C8, hCq, hCv, hC8, hRd⟩ := exists_rdata_A hp1 prop_eq2_1_dExp hq1
  obtain ⟨c5, hc5, hL55⟩ := hl55q q hq1 hq2
  -- s
  obtain ⟨kS, hks⟩ := rpow_neg_small (show 0 < min (g0 * ρD / (48 * (1 + Cs) * δ)) (τ * ρD / 144)
    by positivity)
  set! s : ℝ := (kS : ℝ) with hs
  have hs0 : 0 ≤ s := Nat.cast_nonneg kS
  have hs1 : (2 : ℝ) ^ (-s) ≤ g0 * ρD / (48 * (1 + Cs) * δ) := hks.trans (min_le_left _ _)
  have hs2 : (2 : ℝ) ^ (-s) ≤ τ * ρD / 144 := hks.trans (min_le_right _ _)
  -- the constants of the conditions on K
  set! b0 : ℕ := kA + 3 with hb0_def
  set! Lc := Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8 with hLc
  set! EB := |Real.logb 2 Cq| / q + |Real.logb 2 Cv| + |Real.logb 2 C8| with hEB
  set! Q1 := (1 / q) * Real.logb 2 (max Cq 1) + c5 with hQ1
  have hQ10 : 0 ≤ Q1 := by
    have := Real.logb_nonneg (b := 2) (by norm_num) (le_max_right Cq 1)
    positivity
  set! c'' := 32 * c3 * Cc * δ / (αE * ct) with hc''
  obtain ⟨kν, hkν⟩ := rpow_neg_small (show 0 < ζ / (18 * Cc * Cs) by positivity)
  have htρ : 0 < τ * ρD := by positivity
  obtain ⟨K1, hK1⟩ := exists_nat_ge' (96 * Cs * ((b0 : ℝ) + 1)) ((1 - dExp) ^ 2) (by positivity)
  obtain ⟨K2, hK2⟩ := exists_nat_ge' (48 * Cs * |Lc|) ((1 - dExp) ^ 2) (by positivity)
  obtain ⟨K3, hK3⟩ := exists_nat_ge' ((Real.logb 2 6 + 2 * b0) * Cs) (τ * ρD) htρ
  obtain ⟨K4, hK4⟩ := exists_nat_ge' (EB * Cs) (τ * ρD) htρ
  obtain ⟨K5, hK5⟩ := exists_nat_ge' ((2 + 2 * Real.logb 2 C12) * Cs) (τ * ρD) htρ
  obtain ⟨K6, hK6⟩ := exists_nat_ge' (Q1 * Cs) (τ * ρD) htρ
  obtain ⟨K7, hK7⟩ := exists_nat_ge' (c3 * Cc * Cs) (τ / 3 * ρD) (by positivity)
  obtain ⟨K8, hK8⟩ := exists_nat_ge' (c'' * Cs) (τ / 3 * ρD) (by positivity)
  obtain ⟨K9, hK9⟩ := exists_nat_ge' (|Real.logb 2 Cv| * Cs) (τ * ρD) htρ
  obtain ⟨K10, hK10⟩ := exists_nat_ge' (kν) (ν / 3) (by positivity)
  obtain ⟨K11, hK11⟩ := exists_nat_ge' (12 * Cs * (1 + CB)) (ζ * ρD) (by positivity)
  obtain ⟨K12, hK12⟩ := exists_nat_ge' (D0 * 2 ^ R) δ hδ0
  obtain ⟨K13, hK13⟩ := exists_nat_ge' (8 * Cl * ((Q : ℝ) + 2)) ν hν
  set! K := max (max (max (max 2 K0A) (max K031 K1)) (max (max K2 K3) (max K4 K5)))
    (max (max (max K6 K7) (max K8 K9)) (max (max K10 K11) (max K12 K13))) with hK_def
  have hK2' : 2 ≤ K := by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]
  have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K from lt_of_lt_of_le two_pos hK2')
  have kK1 := hK1 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have kK2 := hK2 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have kK3 := hK3 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have kK4 := hK4 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have kK5 := hK5 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have kK6 := hK6 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have kK7 := hK7 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have kK8 := hK8 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have kK9 := hK9 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have kK10 := hK10 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have kK11 := hK11 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have kK12 := hK12 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have kK13 := hK13 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  obtain ⟨m0, hselA4⟩ := hselA3 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have hK31' : Prop6_2.P31Concl α γ gg κx A Λ ε31 r0 B CB0 K := hK31 K (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true])
  have hP : Prop6_2.P31Concl α γ gg κx A Λ ε31 r0 B CB K := by
    intro Ω ρ _ _ σ' P x y S n' major hy
    obtain ⟨E, X, h1, h2, h3⟩ := hK31' σ' P x y S n' major hy
    exact ⟨E, X, h1, h2.trans (le_max_left _ _), h3⟩
  have hδK0 : 0 < δ * K := by positivity
  have hDb : Rectangles.Dbar (δ * K) R = ρD * K := Dbar_eq hδK0 hR1
  -- the model: m large
  set! ε52 := min ((1 - dExp) ^ 2 / 48) (τ * ρD / 3) with hε52
  have hε520 : 0 < ε52 := by positivity
  set! η := min (1 / 2) (min (τ * ρD / 1152) (g0 * ρD * (1 - dExp) / (384 * (1 + Cs) * δ))) with hη
  have hη0 : 0 < η := by positivity
  set! Lmin := max (max (max 1 (K : ℝ)) (max (64 * s / (1 - dExp)) (144 * s / (1 - dExp) ^ 2)))
    (max (max (3 * c3 * Cc * δ * K * (1 + 4 / αE) / (2 * τ * ρD)) (2 * K / g0)) (δ * K / 7))
    with hLmin
  have hLev : ∀ c : ℝ, ∀ᶠ m in atTop, c ≤ (M (φ m)).L2 := by
    intro c
    obtain ⟨N0, hN0⟩ := exists_nat_gt c
    filter_upwards [eventually_ge_atTop (max m1 (2 ^ N0))] with m hm
    have hφm : m ≤ φ m := hφ.id_le m
    have hF : (M (φ m)).F.m = φ m := (hM1 (φ m) (le_trans (le_max_left m1 (2 ^ N0)) (le_trans hm hφm))).1
    have h2m : (2 : ℝ) ^ N0 ≤ (φ m : ℝ) := by
      have : 2 ^ N0 ≤ φ m := le_trans (le_max_right m1 (2 ^ N0)) (le_trans hm hφm)
      exact_mod_cast this
    unfold TreeModel.L2
    rw [hF, Real.le_logb_iff_rpow_le one_lt_two (lt_of_lt_of_le (by positivity) h2m)]
    calc (2 : ℝ) ^ c ≤ 2 ^ (N0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hN0.le
      _ = 2 ^ N0 := Real.rpow_natCast 2 N0
      _ ≤ _ := h2m
  have hev := ((((hLev Lmin).and (hφ.tendsto_atTop.eventually (hbev 1 one_pos))).and
    (hφ.tendsto_atTop.eventually (h52ev ε52 hε520))).and
    (hφ.tendsto_atTop.eventually (hJev η hη0))).and (eventually_ge_atTop (max m0 m1))
  obtain ⟨m, ⟨⟨⟨⟨hLm, hbm⟩, h52m⟩, hJm⟩, hmm⟩⟩ := hev.exists
  have hL1 : 1 ≤ (M (φ m)).L2 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hLm
  have hLK : (K : ℝ) ≤ (M (φ m)).L2 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hLm
  have hLs1 : 64 * s / (1 - dExp) ≤ (M (φ m)).L2 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hLm
  have hLs2 : 144 * s / (1 - dExp) ^ 2 ≤ (M (φ m)).L2 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) hLm
  have hLc3 : 3 * c3 * Cc * δ * K * (1 + 4 / αE) / (2 * τ * ρD) ≤ (M (φ m)).L2 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hLm
  have hLg : 2 * K / g0 ≤ (M (φ m)).L2 :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hLm
  have hLδ : δ * K / 7 ≤ (M (φ m)).L2 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLm) |>.trans
    le_rfl
  have hL0 : 0 < (M (φ m)).L2 := by linarith only [hL1]
  have hmm0 : m0 ≤ m := le_trans (le_max_left _ _) hmm
  have hmm1 : m1 ≤ φ m := le_trans (le_max_right _ _) (le_trans hmm (hφ.id_le m))
  have hMM1 := hM1 (φ m) hmm1
  have hm2 : 2 ≤ (M (φ m)).F.m := (hM2 (φ m)).1
  have hNup : (M (φ m)).N ≤ 2 * (M (φ m)).F.m ^ 10 := (hM2 (φ m)).2
  have hNlow : (M (φ m)).F.m ^ 10 ≤ (M (φ m)).N := by rw [hMM1.1]; exact hMM1.2.1
  -- the remaining facts on the constants
  have hη1a : η1 ≤ (1 - dExp) * (g0 / 2) / 12 := min_le_left _ _
  have hη1b : η1 ≤ 1 / 4 := min_le_right _ _
  have hgg : gg ≤ g1 := min_le_left _ _
  have hCl : (1 / (-Real.logb 2 (1 - lam)) + 1) * (-Real.logb 2 lam) ≤ Cl := le_rfl
  have hb0 : 4 * A ≤ (2 : ℝ) ^ b0 := by
    show (4 : ℝ) * 2 ^ (kA + 1) ≤ 2 ^ (kA + 3)
    rw [show (2 : ℝ) ^ (kA + 3) = 4 * 2 ^ (kA + 1) by ring]
  have hb1 : 1 ≤ b0 := by show 1 ≤ kA + 2 + 1; exact Nat.le_add_left 1 (kA + 2)
  have hε52a : ε52 ≤ (1 - dExp) ^ 2 / 48 := min_le_left _ _
  have hε52b : ε52 ≤ τ * ρD / 3 := min_le_right _ _
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hη3 : η ≤ τ * ρD / 1152 := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ g0 * ρD * (1 - dExp) / (384 * (1 + Cs) * δ) :=
    (min_le_right _ _).trans (min_le_right _ _)
  -- the segment parameters and the contradiction
  obtain ⟨o, ho, hsel0⟩ := hselA4 m hmm0
  exact final_step hd hsc hshS hrposS hnearS hevS hEq6_8 hdepth hd0 hβ0 hβ2 hlam0 hlam01 hα hα12 hg0
    hlam hlam1 hct hct0 hCs hCs0 hc2 hc3 hαE hC12 hGP hpaths hC7 hCc0 hCbig hζ hη1a hη1b hτ hζ0
    hη10 hτ0 hCv' hCv'0 hgg0 hgg hν_def hν he_def hCl hCl0 he'_def hΛ hθA hθκ hθx hkA1 hkA hkκ1
    hkκ hkx1 hkx hJxA hJxκ hJxx hA4 h2A hb0 hb1 hκ_def hκ0 hκ1 hκx_def hκx0 hκx1 hε31 hε310 hB1
    hBc hCB hD0 hδ0 hδ1 hδν hδb hδc hδd hCsCcδ hR1 hu5 hρD0 hρDδ hϑ0 hϑ1 hϑ2 hq1q hq1 hCq hCv hC8
    hRd hc5 hL55 hs0 hs1 hs2 hLc hEB hQ1 hQ10 hc'' hkν hK2' hKr kK1 kK2 kK3 kK4 kK5 kK6 kK7 kK8
    kK9 kK10 kK11 kK12 kK13 hP hδK0 hDb hε520 hε52a hε52b hη0 hη2 hη3 hη4 (M (φ m)) hL1 hLK hLs1 hLs2
    hLc3 hLg hLδ hm2 hNup hNlow hbm.1 h52m hJm.2.1 ho hsel0

end Thm2_2
end Halving
