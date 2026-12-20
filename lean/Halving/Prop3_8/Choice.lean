module

public import Halving.Prop3_8.ChoiceInst
public import Halving.Prop3_8.Invariance
public import Halving.Flags.Lemma5_2Eq5_2
public import Halving.SlopeTree.Geom

@[expose] public section

noncomputable section

open Classical Filter

namespace Halving
namespace Prop3_8

open Finset Process SlopeTree TreeInput Packing

theorem canonical_subdivision_eq (Q : HorizontalSubdivision)
    {M : TreeModel} {σ : SegPar} {A C δK κ : ℝ} {b0 R : ℕ} {hA : 1 ≤ A}
    (hM : Q.M = M) (hseg : Q.seg = σ) (hAeq : Q.params.A = A) (hCeq : Q.params.Cc = C)
    (hb0 : Q.params.b0 = b0) (hδK : Q.params.δK = δK) (hR : Q.params.nR = R)
    (hκ : Q.params.κ = κ) :
    ({ M := Q.M, seg := Q.seg, params := { Q.params with J := 0, tail := 0 },
       length := canonicalLength Q.M Q.seg, length_ne := Nat.succ_ne_zero _,
       A_ge_one := Q.A_ge_one } : HorizontalSubdivision) =
    { M := M, seg := σ, params := ⟨A, C, b0, δK, R, 0, κ, 0⟩,
      length := canonicalLength M σ, length_ne := Nat.succ_ne_zero _,
      A_ge_one := hA } := by
  cases Q with
  | mk QM Qseg Qpar Qlen Qlen_ne QA1 =>
    cases Qpar with
    | mk pA pCc pb0 pδK pnR pJ pκ ptail =>
      dsimp only at hM hseg hAeq hCeq hb0 hδK hR hκ
      subst hM hseg hAeq hCeq hb0 hδK hR hκ
      rfl

theorem horizontal_bounds_of (hd : dExp < 1) (hgood : HGood)
    (hdepth : DepthStmt) (hnextS : NextSegStmt) (hrposS : RposStmt) (hpathsS : PathsStmt)
    (hl62S : L62Stmt) (hnearS : NearStmt)
    (F : HorizontalSlopeFamily) (hF : F.valid)
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ : ζ < (1 - dExp) * F.g0 / 10) :
    ∃ C₀ : ℝ, 4 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ κx₀ : ℝ, 0 < κx₀ ∧ κx₀ < 1 / 2 ∧ ∀ κx : ℝ, 0 < κx → κx ≤ κx₀ →
    ∃ A₀ : ℝ, ∃ hA₀ : 1 ≤ A₀, ∀ A : ℝ, ∀ hA : A₀ ≤ A,
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1 / 2 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    ∃ q₀ : ℝ, 1 / dExp < q₀ ∧ ∀ q : ℝ, 1 / dExp < q → q ≤ q₀ →
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
    1 ≤ Rectangles.Dh (δ * K) (R - 1) ∧
    ∀ᶠ m in atTop,
      let Q := paperSubdivision F C A (hA₀.trans hA) κ B δ R K m
      0 < Q.WStar ∧ (1 - dExp) * F.g0 / 2 * Q.WStar ≤ Q.H ∧ Q.H ≤ ζ * Q.WStar := by
  have hd12 : 1 / 2 ≤ dExp := half_le_dExp
  have hd0 : 0 < dExp := by linarith only [hd12]
  have hβ0 : 0 < (1 - dExp) := by linarith only [hd]
  have hβ1 : (1 - dExp) ≤ 1 / 2 := by linarith only [hd12]
  have hβ2 : (1 - dExp) ^ 2 ≤ (1 - dExp) / 2 := by nlinarith only [hβ0, hβ1]
  have hp : 1 < 1 / dExp := by rw [lt_div_iff₀ hd0]; linarith only [hd]
  have hp1 : (1 : ℝ) ≤ 1 / dExp := hp.le

  obtain ⟨hg0, hφ, hlam0, hlam01, hα, hα12, hγ, hγ1, -, hg1, hg11, hΛ₀1,
    hSize, hbev, hSelEv⟩ := hF
  obtain ⟨B0A, hselB⟩ := eventually_atTop.1 hSelEv

  have h52ev : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      ∀ (I : Set ℝ), I.OrdConnected →
        ∀ (U : Finset (Fin (F.models m).N)) (E : Finset (ℕ × Fin (F.models m).N)),
        (∀ f ∈ E, f ∈ (F.models m).F.flags → (F.models m).F.flagSlope f ∈ I ∧ f.2 ∈ U) →
        0 < (F.models m).F.prob E →
        -Real.logb 2 ((F.models m).F.r I U) ≤ dExp * (-Real.logb 2 ((F.models m).F.prob E)) +
          (1 - dExp) * max (-Real.logb 2 ((F.models m).F.prob E) - (F.models m).L2) 0 +
            ε * (F.models m).L2 := by
    intro ε hε
    obtain ⟨δ52, hδ52, m052, hu52⟩ := Flags.lemma5_2_eq5_2_unif hp prop_eq2_1_dExp ε hε
    simp only [one_div_one_div] at hu52
    filter_upwards [hSize, hbev δ52 hδ52,
      hφ.tendsto_atTop.eventually (eventually_ge_atTop m052)] with m hSm hbm hm0
    have hL2eq : (F.models m).L2 = Real.logb 2 (F.indices m) := by
      unfold TreeModel.L2; rw [hSm.1]
    intro I hI U E hE hpos
    rw [hL2eq]
    exact hu52 (F.indices m) hm0 (F.models m).F hSm.1 hbm.1 I hI U E hE hpos

  obtain ⟨CA, CI, CL, hCL, hG⟩ := geomHyp_holds
  have hlogev : ∀ L0 : ℝ, ∀ᶠ m : ℕ in atTop, L0 ≤ Real.log (F.indices m : ℝ) := fun L0 =>
    hφ.tendsto_atTop.eventually
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L0)
  have hJev : ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      (F.models m).T.E (fun f => ∑ i ∈ range ((F.models m).stop f), (F.models m).T.J i f) ≤
        (F.models m).Θ + η * (F.models m).L2 := by
    intro η hη
    obtain ⟨δJ, hδJ, L0J, hbndJ⟩ := Forks.cor4_3_geom (1 / dExp) hp CA CI CL hCL hη
    simp only [one_div_one_div] at hbndJ
    filter_upwards [hSize, hbev δJ hδJ, hlogev L0J,
      hφ.tendsto_atTop.eventually (eventually_ge_atTop (2 : ℕ))] with m hSm hbm hLm hm2
    have hw' : ((F.models m).F.m : ℝ) ^ (-(dExp + δJ)) ≤ (F.models m).F.b := by
      simpa only [hSm.1] using hbm.1
    have hNm' : (F.models m).N ≤ 2 * (F.models m).F.m ^ 10 := by
      rw [hSm.1, hSm.2]; omega
    have hFm2 : 2 ≤ (F.models m).F.m := by rwa [hSm.1]
    have hL' : L0J ≤ Real.log (F.models m).C.m := by
      change L0J ≤ Real.log (F.models m).F.m
      rwa [hSm.1]
    exact ((F.models m).cor4_3_bound hbndJ
      (hG _ (F.models m).F (F.models m).hm (F.models m).θ (F.models m).hθ
        (F.models m).gen (F.models m).hx (F.models m).hσ)
      ((F.models m).log_inv_b_le hw') ((F.models m).log_card_le hNm' hFm2) hL').2.1

  have hLev : ∀ c : ℝ, ∀ᶠ m in atTop, c ≤ (F.models m).L2 := by
    intro c
    obtain ⟨N0, hN0⟩ := exists_nat_gt c
    filter_upwards [hSize,
      hφ.tendsto_atTop.eventually (eventually_ge_atTop (2 ^ N0))] with m hSm hm
    have h2m : (2 : ℝ) ^ N0 ≤ (F.indices m : ℝ) := by exact_mod_cast hm
    unfold TreeModel.L2
    rw [hSm.1, Real.le_logb_iff_rpow_le one_lt_two (lt_of_lt_of_le (by positivity) h2m)]
    calc (2 : ℝ) ^ c ≤ 2 ^ (N0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hN0.le
      _ = 2 ^ N0 := Real.rpow_natCast 2 N0
      _ ≤ _ := h2m

  set! ct := -Real.logb 2 (1 - F.lam0) with hct
  have hct0 : 0 < ct :=
    neg_pos.2 (Real.logb_neg one_lt_two (by linarith only [hlam01]) (by linarith only [hlam0]))
  set! Cs := 1 / ct + 3 with hCs
  have hCs0 : 0 < Cs := by positivity
  obtain ⟨c2, hc2, hl62α⟩ := hl62S hd
  obtain ⟨αE, γE, hαE, hαE1, hγE, hGP⟩ := hgood F.lam0 F.α F.γ F.r0 hlam0 hlam01 hα hγ
  obtain ⟨c3, hc3, hl62q⟩ := hl62α αE hαE hαE1
  obtain ⟨C12, hC12, hpaths⟩ := hpathsS
  set! η1 := min (ζ / 2) (1 / 4) with hη1
  have hη1a : η1 ≤ (1 - dExp) * F.g0 / 12 :=
    (min_le_left _ _).trans (by linarith only [hζ, hζ0])
  have hη1b : η1 ≤ 1 / 4 := min_le_right _ _
  set! τ := η1 / 9 with hτ
  have hη10 : 0 < η1 := by positivity
  have hτ0 : 0 < τ := by positivity
  set! ν := Prop7_1.nu F.α F.g with hν_def
  have hν : 0 < ν := Prop3_7.nu_pos hα (by linarith only [hα12]) hg1

  set! C₀ := max 7 (2 * (1 + dExp) / c3 + 1) with hC₀
  have hC₀4 : 4 < C₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C₀, hC₀4, fun C hC => ?_⟩
  have hC7 : 7 ≤ C := (le_max_left _ _).trans hC
  have hCc0 : 0 < C := by linarith only [hC7]
  have hCbig : 1 ≤ c3 / 2 * C - dExp := by
    have h1 : 2 * (1 + dExp) / c3 + 1 ≤ C := (le_max_right _ _).trans hC
    have h2 : c3 / 2 * (2 * (1 + dExp) / c3 + 1) = 1 + dExp + c3 / 2 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c3 / 2 by positivity)
    linarith only [h2, h3, hc3]
  set! Cv' := (1 + 2 / (1 - dExp)) * (1 + 2 * Cs) * (C + 1) with hCv'
  have hCv'0 : 0 < Cv' := by positivity
  set! Λ := F.Λ0 + ν + C + 1 with hΛ
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ, hΛ₀1, hν, hCc0]
  set! θA := τ / (6 * (1 + C) * (1 + Cs)) with hθA
  set! θκ := τ * (C - 1) / (3 * c3 * C * (1 + C) * (1 + Cs)) with hθκ
  set! θx := ζ / (36 * (1 + C) * (1 + Cs)) with hθx
  have hθA0 : 0 < θA := by positivity
  have hθκ0 : 0 < θκ := by
    have : 0 < C - 1 := by linarith only [hC7]
    positivity
  have hθx0 : 0 < θx := by positivity
  set! ε71 := ζ / (6 * C * (1 + Cs)) with hε71
  have hε710 : 0 < ε71 := by positivity
  obtain ⟨κx₀, hκx₀0, hκx₀lt, hκx_spec⟩ := exists_kappa_small hθx0
  refine ⟨κx₀, hκx₀0, hκx₀lt, fun κx hκx0 hκx => ?_⟩
  have hκx1 : κx ≤ 1 / 2 := hκx.trans hκx₀lt.le
  have hkx : 576 * κx * (1 + Real.logb 2 (1 / κx)) ≤ θx := hκx_spec κx hκx0 hκx

  obtain ⟨A₀, hA₀4, hA₀_spec⟩ := exists_A_large hθA0
  have hA₀ : 1 ≤ A₀ := by linarith only [hA₀4]
  refine ⟨A₀, hA₀, fun A hA => ?_⟩
  have hA4 : 4 ≤ A := hA₀4.trans hA
  have hkA : 576 * (2 / A) * (1 + Real.logb 2 (1 / (2 / A))) ≤ θA := hA₀_spec A hA
  set! b0 : ℕ := jA A with hb0_def
  have hb0 : 4 * A ≤ (2 : ℝ) ^ b0 := four_mul_le_two_pow_jA (hA₀.trans hA)
  have hb1 : 1 ≤ b0 := one_le_jA A

  obtain ⟨κ₀, hκ₀0, hκ₀lt, hκ₀_spec⟩ := exists_kappa_small hθκ0
  refine ⟨κ₀, hκ₀0, hκ₀lt, fun κ hκ0 hκ => ?_⟩
  have hκ1 : κ ≤ 1 / 2 := hκ.trans hκ₀lt.le
  have hkκ : 576 * κ * (1 + Real.logb 2 (1 / κ)) ≤ θκ := hκ₀_spec κ hκ0 hκ
  obtain ⟨Jx, hJx⟩ := exists_two_pow_small (show 0 < min θA (min θκ θx) by positivity) 32
  have hJxA : 32 / (2 : ℝ) ^ Jx ≤ θA := hJx.trans (min_le_left _ _)
  have hJxκ : 32 / (2 : ℝ) ^ Jx ≤ θκ := hJx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hJxx : 32 / (2 : ℝ) ^ Jx ≤ θx := hJx.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨B071, hB71⟩ := Prop3_7.exists_P71Concl (r0 := F.r0) (κx := κx) (A := A) (Λ := Λ) (ε := ε71)
    hα hα12 hγ hγ1 hg1 hg11 hκx0 (by linarith only [hκx1]) (hA₀.trans hA) hΛ1 hε710
  obtain ⟨D0, hD0⟩ := Lemma6_3.hypDisp_of_scale (A := A) (κ := κ) (γ := γE) (Cc := C)
    hγE hκ0 (by linarith only [hC7])

  set! B₀ : ℕ := max (max B0A B071) 1 with hB₀
  refine ⟨B₀, fun B hB => ?_⟩
  obtain ⟨K0A, hselK⟩ :=
    eventually_atTop.1 (hselB B (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hB))
  obtain ⟨CB0, K071, hK71⟩ :=
    hB71 B (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hB)
  set! CB := max CB0 0 with hCB_def
  have hCB : 0 ≤ CB := le_max_right _ _

  set! δ₀ := min (min 1 ν) (min ((1 - dExp) ^ 2 / (48 * (1 + Cs) * C)) (min (ct / (4 * c2 * C))
    (min (τ * αE * ct / (12 * c3 * C * Cv')) (ζ * ν / (18 * C * Cv'))))) with hδ₀_def
  have hδ₀0 : 0 < δ₀ := by positivity
  refine ⟨δ₀, hδ₀0, fun δ hδ0 hδ => ?_⟩
  have hδ1 : δ ≤ 1 := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδν : δ ≤ ν := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδa : δ ≤ (1 - dExp) ^ 2 / (48 * (1 + Cs) * C) :=
    hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδb : δ ≤ ct / (4 * c2 * C) :=
    hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδc : δ ≤ τ * αE * ct / (12 * c3 * C * Cv') :=
    hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hδd : δ ≤ ζ * ν / (18 * C * Cv') :=
    hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hCsCcδ : Cs * C * δ ≤ (1 - dExp) ^ 2 / 48 := by
    have := mul_le_mul_of_nonneg_left hδa (show 0 ≤ Cs * C by positivity)
    have e : Cs * C * ((1 - dExp) ^ 2 / (48 * (1 + Cs) * C)) =
        (1 - dExp) ^ 2 / 48 * (Cs / (1 + Cs)) := by
      field_simp
    have h1 : Cs / (1 + Cs) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only []
    have h2 : (1 - dExp) ^ 2 / 48 * (Cs / (1 + Cs)) ≤ (1 - dExp) ^ 2 / 48 :=
      mul_le_of_le_one_right (by positivity) h1
    linarith only [this, e, h2]

  obtain ⟨R0, hR0⟩ := exists_nat_ge (12 * C * CB * Cs / ζ)
  set! R₀ : ℕ := R0 + 1 with hR₀_def
  have hR₀1 : 1 ≤ R₀ := Nat.le_add_left 1 R0
  refine ⟨R₀, hR₀1, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := hR₀1.trans hR
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hu5 : 2 * C * CB * Cs / R ≤ ζ / 6 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 12 * C * CB * Cs / ζ ≤ R := by
      calc 12 * C * CB * Cs / ζ ≤ R0 := hR0
        _ ≤ R := by exact_mod_cast (Nat.le_succ R0).trans hR
    rw [div_le_iff₀ hζ0] at h1
    linarith only [h1]
  have h2R : (1 : ℝ) < 2 ^ R := one_lt_pow₀ (by norm_num) (by omega)
  set! ρD := R * δ / (2 ^ R - 1) with hρD
  have hρD0 : 0 < ρD := div_pos (by positivity) (by linarith only [h2R])
  have hρDδ : ρD ≤ δ := by
    rw [hρD, div_le_iff₀ (by linarith only [h2R])]
    have : (R : ℝ) + 1 ≤ 2 ^ R := by
      have := Nat.lt_two_pow_self (n := R)
      exact_mod_cast this
    have h3 := mul_le_mul_of_nonneg_left this hδ0.le
    linarith only [h3]

  let ϑ₀ := min ((1 - dExp) ^ 2 / 48) (min (η1 * ρD / 2) (1 / 8))
  have hϑ₀ : 0 < ϑ₀ := by unfold ϑ₀; positivity
  have hϑ₀8 : ϑ₀ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hdϑ₀ : 0 < dExp - ϑ₀ := by linarith only [hϑ₀8, hd12]
  let q₀ := min (1 / (dExp - ϑ₀)) (1 / dExp + 1)
  have hq₀ : 1 / dExp < q₀ := lt_min
    (one_div_lt_one_div_of_lt hdϑ₀ (sub_lt_self _ hϑ₀)) (lt_add_one _)
  refine ⟨q₀, hq₀, fun q hq1 hqq => ?_⟩
  have hq0 : 0 < q := lt_trans (by positivity) hq1
  have hq2 : q ≤ 1 / dExp + 1 := hqq.trans (min_le_right _ _)
  let ϑ := dExp - 1 / q
  have hϑ0 : 0 < ϑ := by
    have h := one_div_lt_one_div_of_lt (by positivity) hq1
    rw [one_div_one_div] at h
    exact sub_pos.mpr h
  have hϑ : ϑ ≤ ϑ₀ := by
    have h := one_div_le_one_div_of_le hq0 (hqq.trans (min_le_left _ _))
    rw [one_div_one_div] at h
    exact sub_le_comm.mp h
  have hϑ1 : ϑ ≤ (1 - dExp) ^ 2 / 48 := hϑ.trans (min_le_left _ _)
  have hϑ2 : ϑ ≤ η1 * ρD / 2 := hϑ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq1q : 1 / q = dExp - ϑ := (sub_sub_cancel _ _).symm
  obtain ⟨Cq, Cv, C8, hCq, hCv, hC8, hRd⟩ := exists_rdata_A hp1 prop_eq2_1_dExp hq1
  obtain ⟨c5, hc5, hL62⟩ := hl62q q hq1 hq2

  obtain ⟨kS, hks⟩ := rpow_neg_small
    (show 0 < min (F.g0 * ρD / (48 * (1 + Cs) * δ)) (τ * ρD / 144) by positivity)
  set! s : ℝ := (kS : ℝ) with hs
  have hs0 : 0 ≤ s := Nat.cast_nonneg kS
  have hs1 : (2 : ℝ) ^ (-s) ≤ F.g0 * ρD / (48 * (1 + Cs) * δ) := hks.trans (min_le_left _ _)
  have hs2 : (2 : ℝ) ^ (-s) ≤ τ * ρD / 144 := hks.trans (min_le_right _ _)

  set! Lc := Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8 with hLc
  set! EB := |Real.logb 2 Cq| / q + |Real.logb 2 Cv| + |Real.logb 2 C8| with hEB
  set! Q1 := (1 / q) * Real.logb 2 (max Cq 1) + c5 with hQ1
  have hQ10 : 0 ≤ Q1 := by
    have := Real.logb_nonneg (b := 2) (by norm_num) (le_max_right Cq 1)
    positivity
  set! c'' := 24 * c3 * C * δ / (αE * ct) with hc''
  obtain ⟨kν, hkν⟩ := rpow_neg_small (show 0 < ζ / (18 * C * Cs) by positivity)
  have htρ : 0 < τ * ρD := by positivity
  obtain ⟨K1, hK1⟩ := exists_nat_ge' (96 * Cs * ((b0 : ℝ) + 1)) ((1 - dExp) ^ 2) (by positivity)
  obtain ⟨K2, hK2⟩ := exists_nat_ge' (48 * Cs * |Lc|) ((1 - dExp) ^ 2) (by positivity)
  obtain ⟨K3, hK3⟩ := exists_nat_ge' ((Real.logb 2 12 + 2 * (b0 : ℝ)) * Cs) (τ * ρD) htρ
  obtain ⟨K4, hK4⟩ := exists_nat_ge' (EB * Cs) (τ * ρD) htρ
  obtain ⟨K5, hK5⟩ := exists_nat_ge' ((2 + 2 * Real.logb 2 C12) * Cs) (τ * ρD) htρ
  obtain ⟨K6, hK6⟩ := exists_nat_ge' (Q1 * Cs) (τ * ρD) htρ
  obtain ⟨K7, hK7⟩ := exists_nat_ge' (2 * c3 * C * Cs) (τ / 3 * ρD) (by positivity)
  obtain ⟨K8, hK8⟩ := exists_nat_ge' (c'' * Cs) (τ / 3 * ρD) (by positivity)
  obtain ⟨K9, hK9⟩ := exists_nat_ge' (|Real.logb 2 Cv| * Cs) (τ * ρD) htρ
  obtain ⟨K10, hK10⟩ := exists_nat_ge' (kν : ℝ) (ν / 3) (by positivity)
  obtain ⟨K11, hK11⟩ := exists_nat_ge' (12 * Cs * (1 + CB)) (ζ * ρD) (by positivity)
  obtain ⟨K12, hK12⟩ := exists_nat_ge' (max D0 1 * 2 ^ R) δ hδ0
  set! K₀ := max (max (max (max 1 K0A) (max K071 K1)) (max (max K2 K3) (max K4 K5)))
    (max (max (max K6 K7) (max K8 K9)) (max (max K10 K11) K12)) with hK_def
  have hK₀1 : 1 ≤ K₀ := by rw [hK_def]; simp only [le_max_iff, le_refl, true_or]
  refine ⟨K₀, hK₀1, fun K hlarge => ?_⟩

  have hK1' : 1 ≤ K := hK₀1.trans hlarge
  have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K from hK1')
  have kK1 := hK1 K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]) hlarge)
  have kK2 := hK2 K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]) hlarge)
  have kK3 := hK3 K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]) hlarge)
  have kK4 := hK4 K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]) hlarge)
  have kK5 := hK5 K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]) hlarge)
  have kK6 := hK6 K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]) hlarge)
  have kK7 := hK7 K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]) hlarge)
  have kK8 := hK8 K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]) hlarge)
  have kK9 := hK9 K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]) hlarge)
  have kK10 := hK10 K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]) hlarge)
  have kK11 := hK11 K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]) hlarge)
  have kK12' := hK12 K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, or_true]) hlarge)
  have kK12 : D0 * 2 ^ R ≤ δ * K :=
    (mul_le_mul_of_nonneg_right (le_max_left D0 1) (by positivity)).trans kK12'
  have hDmin : 1 ≤ Rectangles.Dh (δ * K) (R - 1) := by
    unfold Rectangles.Dh
    rw [le_div_iff₀ (by positivity), one_mul]
    calc (2 : ℝ) ^ (R - 1) ≤ 2 ^ R := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      _ = 1 * 2 ^ R := (one_mul _).symm
      _ ≤ max D0 1 * 2 ^ R := mul_le_mul_of_nonneg_right (le_max_right D0 1) (by positivity)
      _ ≤ δ * K := kK12'
  have hselM := hselK K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]) hlarge)
  have hK71' : Prop3_7.P71Concl F.α F.γ F.g κx A Λ ε71 F.r0 B CB0 K :=
    hK71 K (le_trans (by rw [hK_def]; simp only [le_max_iff, le_refl, true_or, or_true]) hlarge)
  have hP : Prop3_7.P71Concl F.α F.γ F.g κx A Λ ε71 F.r0 B CB K := by
    intro Ω ρ _ _ σ' P x y S n' balanced hy
    obtain ⟨E, X, h1, h2, h3⟩ := hK71' σ' P x y S n' balanced hy
    exact ⟨E, X, h1, h2.trans (le_max_left _ _), h3⟩
  have hδK0 : 0 < δ * K := by positivity
  have hDb : Rectangles.Dbar (δ * K) R = ρD * K := Dbar_eq hδK0 hR1

  set! ε52 := min ((1 - dExp) ^ 2 / 48) (τ * ρD / 3) with hε52
  have hε520 : 0 < ε52 := by positivity
  have hε52a : ε52 ≤ (1 - dExp) ^ 2 / 48 := min_le_left _ _
  have hε52b : ε52 ≤ τ * ρD / 3 := min_le_right _ _
  set! η := min (1 / 2) (min (τ * ρD / 1152) (F.g0 * ρD * (1 - dExp) / (384 * (1 + Cs) * δ))) with hη
  have hη0 : 0 < η := by positivity
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hη3 : η ≤ τ * ρD / 1152 := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ F.g0 * ρD * (1 - dExp) / (384 * (1 + Cs) * δ) :=
    (min_le_right _ _).trans (min_le_right _ _)
  set! Lmin := max (max (max 1 (K : ℝ)) (max (64 * s / (1 - dExp)) (144 * s / (1 - dExp) ^ 2)))
    (max (3 * c3 * C * δ * K * (1 + 4 / αE) / (2 * τ * ρD)) (δ * K / 7))
    with hLmin

  refine ⟨hDmin, ?_⟩
  filter_upwards [hSize, hφ.tendsto_atTop.eventually (eventually_ge_atTop (2 : ℕ)),
    hLev Lmin, hbev 1 one_pos, h52ev ε52 hε520, hJev η hη0, hselM] with m hSm hm2_idx hLm hbm h52m hJm hselm
  let Q := paperSubdivision F C A (hA₀.trans hA) κ B δ R K m
  have hL1 : 1 ≤ (F.models m).L2 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hLm
  have hLK : (K : ℝ) ≤ (F.models m).L2 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hLm
  have hLs1 : 64 * s / (1 - dExp) ≤ (F.models m).L2 := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) hLm
  have hLs2 : 144 * s / (1 - dExp) ^ 2 ≤ (F.models m).L2 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) hLm
  have hLc3 : 3 * c3 * C * δ * K * (1 + 4 / αE) / (2 * τ * ρD) ≤ (F.models m).L2 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLm
  have hLδ : δ * K / 7 ≤ (F.models m).L2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLm
  have hm2 : 2 ≤ (F.models m).F.m := by rw [hSm.1]; exact hm2_idx
  have hNup : (F.models m).N ≤ 2 * (F.models m).F.m ^ 10 := by rw [hSm.1, hSm.2]; omega
  have hNlow : (F.models m).F.m ^ 10 ≤ (F.models m).N := by rw [hSm.1, hSm.2]
  have hbm1 : ((F.models m).F.m : ℝ) ^ (-(dExp + 1)) ≤ (F.models m).F.b := by
    rw [hSm.1]; exact hbm.1

  have hEach : ∀ o : Fin K,
      0 < Q.WStar ∧
      (1 - dExp) * (Rectangles.Dbar (δ * K) R * (Q.subdivisions o).Nsel) -
        (1 - dExp) * F.g0 / 2 * Q.WStar ≤ (Q.subdivisions o).H ∧
      (Q.subdivisions o).H ≤ ζ * Q.WStar := by
    intro o
    obtain ⟨Q_o, hQM, hQseg, hQA, hQCc, hQδK, hQR, hQκ, hQb, hnM, hW, hLower, hUpper⟩ :=
      horizontal_bounds_step hd hnextS hrposS hnearS hdepth hd0 hβ0 hβ2 hlam0 hlam01 hα hα12
        hg0 hg1 hΛ₀1 hct hct0 hCs hCs0 hc2 hc3 hαE hC12 hGP hpaths hC7 hCc0 hCbig hη1a hη1b hτ
        hζ0 hτ0 hCv' hCv'0 hν_def hν hΛ hθA hθκ hθx hkA hkκ hkx hJxA hJxκ hJxx hA4 hb0 hb1
        hκ0 hκ1 hκx0 hκx1 hε71 hCB hD0 hδ0 hδ1 hδν hδb hδc hδd hCsCcδ hR1 hu5 hρD0 hρDδ
        hϑ0 hϑ1 hϑ2 hq1q hq1 hCq hCv hC8 hRd hc5 hL62 hs0 hs1 hs2 hLc hEB hQ1 hQ10 hc'' hkν hKr
        kK1 kK2 kK3 kK4 kK5 kK6 kK7 kK8 kK9 kK10 kK11 kK12 hP hδK0 hDb hε520 hε52a hε52b hη0
        hη2 hη3 hη4 (F.models m) hL1 hLK hLs1 hLs2 hLc3 hLδ hm2 hNup hNlow hbm1 h52m hJm o.isLt
    have hInv := H_eq_canonical Q_o (by rw [hQb]; exact hb1) (by rw [hQδK]; exact hδK0)
      (by rw [hQR]; exact hR1) (by rw [hQseg]; exact hK1') hnM
    have hCan := canonical_subdivision_eq Q_o hQM hQseg hQA hQCc
      (by rw [hQb, hb0_def]) hQδK hQR hQκ (hA := hA₀.trans hA)
    have hHo : Q_o.H = (Q.subdivisions o).H :=
      hInv.trans (congrArg HorizontalSubdivision.H hCan)
    have hWo : Q_o.WStar = Q.WStar := by
      unfold HorizontalSubdivision.WStar HorizontalSubdivision.Ncal
        HorizontalSubdivisionFamily.WStar HorizontalSubdivisionFamily.Ncal
      rw [hQM, hQδK, hQR, hQseg]
      rfl
    have hNselo : Q_o.Nsel = (Q.subdivisions o).Nsel := by
      unfold HorizontalSubdivision.Nsel
      rw [hQM, hQseg]
      rfl
    rw [hWo] at hW
    rw [hWo, hNselo, hHo] at hLower
    rw [hWo, hHo] at hUpper
    exact ⟨hW, hLower, hUpper⟩

  have hWQ : 0 < Q.WStar := (hEach ⟨0, by omega⟩).1
  have hSelected : F.g0 * Q.Ncal ≤ Q.Nsel := by
    change F.g0 * ((F.models m).L2 / K) ≤
      (∑ o : Fin K, (F.models m).T.E ((F.models m).nsel F.lam0 F.α F.γ F.r0 K B F.g F.Λ0 o)) / K
    rw [Fin.sum_univ_eq_sum_range (fun o =>
      (F.models m).T.E ((F.models m).nsel F.lam0 F.α F.γ F.r0 K B F.g F.Λ0 o))]
    exact hselm.2.1
  have hLower : (1 - dExp) * F.g0 / 2 * Q.WStar ≤ Q.H := by
    have hSum : (∑ o : Fin K, ((1 - dExp) * (Rectangles.Dbar (δ * K) R * (Q.subdivisions o).Nsel) -
          (1 - dExp) * F.g0 / 2 * Q.WStar)) ≤ ∑ o : Fin K, (Q.subdivisions o).H :=
      sum_le_sum fun o _ => (hEach o).2.1
    have hMean := div_le_div_of_nonneg_right hSum hKr.le
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, Finset.card_univ, Fintype.card_fin] at hMean
    have hMean' : (1 - dExp) * (Rectangles.Dbar (δ * K) R * Q.Nsel) -
        (1 - dExp) * F.g0 / 2 * Q.WStar ≤ Q.H := by
      change _ ≤ (∑ o : Fin K, (Q.subdivisions o).H) / K at hMean
      change (1 - dExp) * (Rectangles.Dbar (δ * K) R * ((∑ o : Fin K, (Q.subdivisions o).Nsel) / K)) -
        (1 - dExp) * F.g0 / 2 * Q.WStar ≤ (∑ o : Fin K, (Q.subdivisions o).H) / K
      rw [sub_div, nsmul_eq_mul, mul_div_cancel_left₀ _ hKr.ne'] at hMean
      simpa only [← mul_div_assoc] using hMean
    have hD0pos : 0 ≤ Rectangles.Dbar (δ * K) R := by
      unfold Rectangles.Dbar
      exact div_nonneg (by positivity) (Rectangles.Zsc_pos hδK0 hR1).le
    have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSelected hD0pos) hβ0.le
    have e : Rectangles.Dbar (δ * K) R * (F.g0 * Q.Ncal) = F.g0 * Q.WStar := by
      change Rectangles.Dbar (δ * K) R * (F.g0 * Q.Ncal) =
        F.g0 * (Rectangles.Dbar (δ * K) R * Q.Ncal)
      ring
    rw [e] at hs
    linarith
  have hUpper : Q.H ≤ ζ * Q.WStar := by
    have hu : (∑ o : Fin K, (Q.subdivisions o).H) ≤ ∑ _ : Fin K, ζ * Q.WStar :=
      sum_le_sum fun o _ => (hEach o).2.2
    change (∑ o : Fin K, (Q.subdivisions o).H) / K ≤ ζ * Q.WStar
    rw [div_le_iff₀ hKr]
    simpa [sum_const, nsmul_eq_mul, mul_comm] using hu
  exact ⟨hWQ, hLower, hUpper⟩

end Prop3_8
end Halving
