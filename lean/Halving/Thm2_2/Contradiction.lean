import Halving.Thm2_2.Hyp
import Halving.Packing.FlagInput
import Halving.Prop6_2.Statement

/-!
# Proof of Theorem 2.2: the contradiction for one model and one choice of the parameters

`contra_inst`: for a tree model `M`, the segment parameters `σ`, the
parameters `Pa` of the process and the random-choice family `fam` on the input `treeInput M σ`, the lower
bound `ℋ ≥ β (g₀/2) W_*/2` (`Packing.thm2_2_lower` with Lemma 5.3 = `Lemma5_3.hL53`, (6.8) = `H_eq6_8`)
and the upper bound `ℋ ≤ ζ W_*` (Proposition 6.2, `Prop6_2.prop6_2_choiceFam`) contradict each other once
`ζ < β (g₀/2)/2` and the numerical conditions of the parameters hold.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Thm2_2

open Finset Process SlopeTree TreeInput Packing

/-- The constants of (2.6) used with the shifts of the random choices: `2/A` (Lemma 5.3), `κ` (Lemma 6.3) and
`κ_x` (Proposition 6.2). -/
def ks (Pa : Params) (κx : ℝ) : Fin 3 → ℝ := ![2 / Pa.A, Pa.κ, κx]

theorem ks_zero (Pa : Params) (κx : ℝ) : ks Pa κx 0 = 2 / Pa.A := rfl
theorem ks_one (Pa : Params) (κx : ℝ) : ks Pa κx 1 = Pa.κ := rfl
theorem ks_two (Pa : Params) (κx : ℝ) : ks Pa κx 2 = κx := rfl

/-- The family `Choices.choiceFam` on the input of a tree model. -/
abbrev fam (M : TreeModel) (σ : SegPar) (Pa : Params) (κx : ℝ) (Jt n : ℕ) [NeZero n] :
    (Fin n → Fin Pa.nR) → Proc M.N M.Φ (ℕ × ℤ) :=
  Choices.choiceFam (treeInput M σ) Pa (ks Pa κx) Jt n

/-- The error of (6.8) is affine in `e_near`, `e_small` and `X`. -/
theorem avg_err_eq6_8 {Θ : Type} [Fintype Θ] {w : Θ → ℝ} (hw1 : ∑ θ, w θ = 1)
    (q Cq c3 c5 α ctK Cc δK : ℝ) (n : ℕ) (eN eS X : Θ → ℝ) :
    avg w (fun θ => Lemma6_3.err_eq6_8 q Cq c3 c5 α ctK Cc δK n (eN θ) (eS θ) (X θ)) =
      Lemma6_3.err_eq6_8 q Cq c3 c5 α ctK Cc δK n (avg w eN) (avg w eS) (avg w X) := by
  unfold Lemma6_3.err_eq6_8 avg
  have e : ∀ θ, w θ * (n * ((1 / q) * Real.logb 2 Cq + c5) + c3 / 2 * Cc * (δK + eN θ + eS θ +
      δK * ((4 / α) * (1 + (6 / ctK) * X θ)))) =
      (n * ((1 / q) * Real.logb 2 Cq + c5) + c3 / 2 * Cc * (δK + δK * (4 / α))) * w θ
        + c3 / 2 * Cc * (w θ * eN θ) + c3 / 2 * Cc * (w θ * eS θ)
        + c3 / 2 * Cc * δK * (4 / α) * (6 / ctK) * (w θ * X θ) := by
    intro θ; ring
  simp only [e, sum_add_distrib, ← mul_sum, ← sum_mul, hw1]
  ring

/-- `HorizInfo.Ev` is the average of `Packing.Ev`. -/
theorem ev_eq (hev : EvStmt) {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] {Θ : Type}
    [Fintype Θ] (w : Θ → ℝ) (π : Θ → Proc N Φ C) (n : ℕ) :
    HorizInfo.Ev w π n = avg w (fun θ => Ev (π θ) n) := by
  unfold HorizInfo.Ev avg Ev Ex
  refine sum_congr rfl fun θ _ => ?_
  congr 1
  refine sum_congr rfl fun g _ => ?_
  congr 1
  unfold Rectangles.SegModel.v
  exact sum_congr rfl fun l _ => hev _ l g

/-- `E Σ_sel D = D̄ E #sel` for the family `Choices.choiceFam`. -/
theorem avgDsel_fam (M : TreeModel) (σ : SegPar) (Pa : Params) (κx : ℝ) (Jt n : ℕ) [NeZero n]
    (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) :
    avg (Choices.wθ n Pa.δK) (fun ω => Dsel (fam M σ Pa κx Jt n ω) n) =
      Rectangles.Dbar Pa.δK Pa.nR * Nsel (fam M σ Pa κx Jt n (fun _ => ⟨0, hR⟩)) n :=
  avg_Dsel_eq (treeInput M σ) (fun _ => rfl) _ (Choices.hDbar (treeInput M σ) Pa (ks Pa κx) Jt n hδ hR)
    (fun _ => ⟨0, hR⟩) n

theorem avg_le_const {Θ : Type} [Fintype Θ] {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    {f : Θ → ℝ} {c : ℝ} (h : ∀ θ, f θ ≤ c) : avg w f ≤ c := by
  have := avg_mono hw h
  rwa [avg_const hw1] at this


/-! ## The contradiction for one model -/

set_option maxHeartbeats 4000000 in
/-- **The contradiction for one model and one choice of the parameters.** -/
theorem contra_inst (hd : dExp < 1) (hsc : SelCountStmt) (hshS : ShortStmt) (hrposS : RposStmt)
    (hnearS : NearStmt) (hevS : EvStmt) (hEq6_8 : H_eq6_8)
    (M : TreeModel) (σ : SegPar) (Pa : Params) (κx : ℝ) (Jt n : ℕ) [NeZero n]
    -- the model
    (hm2 : 2 ≤ M.F.m) (hNup : M.N ≤ 2 * M.F.m ^ 10) (hL2 : 0 < M.L2)
    (hpt0 : (1 / (M.F.c : ℝ)) * (2 : ℝ) ^ ((1 - (1 - (1 + dExp) / 2) / 2) * M.L2) ≤
      (2 : ℝ) ^ (-Pa.δK))
    {ε52 η : ℝ} (hε52 : 0 ≤ ε52) (hη : 0 ≤ η)
    (h52 : ∀ (I : Set ℝ), I.OrdConnected → ∀ (U : Finset (Fin M.N)) (E : Finset (ℕ × Fin M.N)),
      (∀ f ∈ E, f ∈ M.F.flags → M.F.flagSlope f ∈ I ∧ f.2 ∈ U) → 0 < M.F.prob E →
      -Real.logb 2 (M.F.r I U) ≤ dExp * (-Real.logb 2 (M.F.prob E)) +
        (1 - dExp) * max (-Real.logb 2 (M.F.prob E) - M.L2) 0 + ε52 * M.L2)
    (hJE : M.T.E (fun f => ∑ i ∈ range (M.stop f), M.T.J i f) ≤ M.Θ + η * M.L2)
    {g0 : ℝ} (hg0 : 0 < g0)
    (hsel0 : g0 * (M.L2 / σ.K) ≤
      M.T.E (M.nsel σ.lam0 σ.lam σ.α σ.γ σ.r0 σ.K σ.Q σ.B σ.g1 σ.e σ.e' σ.o))
    (hK : 2 ≤ σ.K) (hnU : ∀ g, (pth M σ g).nU ≤ bU σ.o σ.K n)
    {Cs : ℝ} (hCs : 0 ≤ Cs) (hnCs : (n : ℝ) ≤ Cs * (M.L2 / σ.K))
    -- the parameters
    (hA : 4 ≤ Pa.A) (hb0 : 4 * Pa.A ≤ 2 ^ Pa.b0) (hb1 : 1 ≤ Pa.b0) (hC : 7 ≤ Pa.Cc)
    {δ : ℝ} (hδ : 0 < δ) (hδK : Pa.δK = δ * σ.K) (hR : 1 ≤ Pa.nR) (hJt : Jt ≤ Pa.J)
    (hκ0 : 0 < Pa.κ) (hκ1 : Pa.κ ≤ 1 / 2) (hκx0 : 0 < κx) (hκx1 : κx ≤ 1 / 2)
    (hdep : ∀ ω (hH : (fam M σ Pa κx Jt n ω).Hyp) l g, Proc.leafDepth hH l g ≤ Jt)
    -- the local masses
    {q Cq Cv C8 : ℝ} (hq : 1 / dExp < q) (hCq : 0 < Cq) (hCv : 0 < Cv) (hC8 : 0 < C8)
    (hRd : ∀ ω, (fam M σ Pa κx Jt n ω).Hyp →
      ∃ R : (fam M σ Pa κx Jt n ω).model.RData q Cq Cv C8, R.rr = (fam M σ Pa κx Jt n ω).rr)
    {C12 : ℝ} (hC12 : 1 ≤ C12)
    (hch : ∀ ω, Lemma5_3.R_paths_eq5_3 (fam M σ Pa κx Jt n ω).x (fam M σ Pa κx Jt n ω).y
      (fam M σ Pa κx Jt n ω).r C12)
    -- Lemma 5.5 and §6.4
    {c2 c3 c5 αE : ℝ} (hc2p : 0 < c2) (hc3 : 0 < c3) (hc5 : 0 ≤ c5) (hαE : 0 < αE)
    (hL55 : ∀ ω, (fam M σ Pa κx Jt n ω).Hyp → Lemma6_3.HypL55 (fam M σ Pa κx Jt n ω) q c2 c3 c5 αE)
    (hDisp : ∀ ω (hH : (fam M σ Pa κx Jt n ω).Hyp), Lemma6_3.HypDisp (fam M σ Pa κx Jt n ω) hH αE)
    -- Propositions 3.1 and 4.5
    {gg Cl Λ ε31 CB : ℝ} (hoK : σ.o < σ.K) (hα0 : 0 < σ.α) (hα1 : σ.α < 1) (hgg0 : 0 < gg)
    (hgg : gg ≤ σ.g1) (hlam : 0 < σ.lam) (hlam' : σ.lam < 1)
    (hCl : (1 / (-Real.logb 2 (1 - σ.lam)) + 1) * (-Real.logb 2 σ.lam) ≤ Cl) (hB : 1 ≤ σ.B)
    (he : 2 * σ.e ≤ Prop3_1.nu σ.α gg / 4) (he' : Cl * σ.e' ≤ Prop3_1.nu σ.α gg / 4)
    (hBK : Cl * ((σ.Q : ℝ) + 2) * ((Cl + σ.e) * σ.K / σ.B + 2) ≤ Prop3_1.nu σ.α gg * σ.K / 2)
    (hδν : Pa.δK ≤ Prop3_1.nu σ.α gg * σ.K) (hΛ₀Λ : Prop6_2.lam0Cov Cl σ.e σ.Q ≤ Λ)
    (hΛ : Prop6_2.lam0Cov Cl σ.e σ.Q * σ.K + Prop3_1.nu σ.α gg * σ.K + (Pa.Cc + 1) * Pa.δK ≤
      Λ * σ.K)
    (hP : Prop6_2.P31Concl σ.α σ.γ gg κx Pa.A Λ ε31 σ.r0 σ.B CB σ.K) (hε31 : 0 ≤ ε31)
    (hCB : 0 ≤ CB)
    -- the numerical conditions
    {s x τ η1 η2 ζ : ℝ} (hx0 : 0 < x) (hτ : 0 ≤ τ) (hη1 : 0 ≤ η1)
    (hc1 : x + 2 * s + n * (Pa.Cc * Pa.δK + 2 * ((Pa.b0 : ℝ) + 1)) ≤ (1 - (1 + dExp) / 2) * M.L2 / 4)
    (hc2 : (dExp - 1 / q) * M.L2 + dExp * (n * (Pa.Cc * Pa.δK + 2 * ((Pa.b0 : ℝ) + 1)) + s)
      + ε52 * M.L2 + (n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8) + (1 + 1 / q) * s)
      ≤ (1 - dExp) * ((1 - (1 + dExp) / 2) * M.L2 / 4))
    (hCbig : 1 ≤ c3 / 2 * Pa.Cc - dExp)
    (hthr : c2 * (Pa.Cc * Pa.δK / 2) <
      3 * (((σ.K / 2 : ℕ) : ℝ) * min 1 (-Real.logb 2 (1 - σ.lam0))) / 6)
    (hct : 0 < 3 * (((σ.K / 2 : ℕ) : ℝ) * min 1 (-Real.logb 2 (1 - σ.lam0))))
    (hq' : (dExp - 1 / q) * ((1 + dExp) / 2 * M.L2 + η * M.L2) ≤
      η1 * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (he1 : err_eq6_2 dExp (ε52 * M.L2) (12 * M.L2) s x (η * M.L2) ≤
      τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (he2 : err_eq6_1 Pa.b0 n ≤ τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (heB : errB q Cq Cv C8 n ≤ τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (he3a : 3 * Choices.Kgrid (2 / Pa.A) Pa.Cc Jt Pa.J * Cs ≤ τ)
    (he3b : (2 + 2 * Real.logb 2 C12) * n ≤ τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (he4a : n * ((1 / q) * Real.logb 2 (max Cq 1) + c5) ≤
      τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (he4b : c3 / 2 * Pa.Cc * (Pa.δK + 2 * n + Pa.δK * ((4 / αE) * (1 + (6 /
      (3 * (((σ.K / 2 : ℕ) : ℝ) * min 1 (-Real.logb 2 (1 - σ.lam0))))) * (n / Real.log 2)))) ≤
      τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (he4c : c3 / 2 * Pa.Cc * (3 * Choices.Kgrid Pa.κ Pa.Cc Jt Pa.J / (Pa.Cc - 1)) * Cs ≤ τ)
    (he4d : c3 / 2 * Pa.Cc * Pa.δK * (4 / αE) *
      (6 / (3 * (((σ.K / 2 : ℕ) : ℝ) * min 1 (-Real.logb 2 (1 - σ.lam0))))) *
      ((1 + 2 / (1 - dExp)) * (1 + 2 * Cs) * (Pa.Cc + 1)) ≤ τ)
    (he5 : n * Real.logb 2 Cv ≤ τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (hτη : 9 * τ ≤ η2)
    (hsmall : (1 - dExp) * (Pa.δK * (n * (4 * (2 : ℝ) ^ (-s) + η * M.L2 / x))) +
      (η1 + η2) * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)) ≤
      (1 - dExp) * (g0 / 2) / 2 * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (hselN : 2 ≤ g0 * (M.L2 / σ.K))
    (hu1 : 3 * Choices.Kgrid κx Pa.Cc Jt Pa.J * Cs ≤ ζ / 6)
    (hu2 : 3 * Pa.Cc * Cs * (2 : ℝ) ^ (-(Prop3_1.nu σ.α gg * σ.K / 3)) ≤ ζ / 6)
    (hu3 : 3 * Pa.Cc * ((1 + 2 / (1 - dExp)) * (1 + 2 * Cs) * (Pa.Cc + 1)) *
      Rectangles.Dbar Pa.δK Pa.nR / (Prop3_1.nu σ.α gg * σ.K) ≤ ζ / 6)
    (hu4 : Pa.Cc * Cs * ε31 ≤ ζ / 6) (hu5 : 2 * Pa.Cc * CB * Cs / Pa.nR ≤ ζ / 6)
    (hu6 : Cs * (1 + CB) / (Rectangles.Dbar Pa.δK Pa.nR * Real.log 2) ≤ ζ / 6)
    (hη13 : η1 + 3 * τ ≤ 1)
    (hζ : ζ < (1 - dExp) * (g0 / 2) / 2) :
    False := by
  -- basic quantities
  have hd12 : 1 / 2 ≤ dExp := half_le_dExp
  have hd0 : 0 < dExp := by linarith
  have hKr : (0 : ℝ) < σ.K := by exact_mod_cast (show 0 < σ.K by omega)
  have hδK0 : 0 < Pa.δK := by rw [hδK]; positivity
  have hCc0 : 0 ≤ Pa.Cc := by linarith
  set D := Rectangles.Dbar Pa.δK Pa.nR with hD
  have hZ : 0 < Rectangles.Zsc Pa.δK Pa.nR := Rectangles.Zsc_pos hδK0 hR
  have hD0 : 0 < D := div_pos (by exact_mod_cast (show 0 < Pa.nR by omega)) hZ
  set W := D * (M.L2 / σ.K) with hW
  have hW0 : 0 < W := by positivity
  have hq0 : 0 < q := lt_trans (by positivity) hq
  have hdq : 1 / q ≤ dExp := by
    have := one_div_lt_one_div_of_lt (by positivity) hq
    rw [one_div_one_div] at this
    exact this.le
  -- the family
  set w := Choices.wθ n Pa.δK with hw_def
  have hw : ∀ ω : Fin n → Fin Pa.nR, 0 ≤ w ω := Choices.wθ_nonneg hδK0 hR
  have hw1 : ∑ ω : Fin n → Fin Pa.nR, w ω = 1 := Choices.sum_wθ hδK0 hR
  have hH : ∀ ω, (fam M σ Pa κx Jt n ω).Hyp := fun ω =>
    hyp_A (fam M σ Pa κx Jt n ω) rfl (by show 1 ≤ Pa.A; linarith)
  have hμ : ∀ ω, (fam M σ Pa κx Jt n ω).μ = fun _ => 1 / (Fintype.card M.Φ : ℝ) := fun ω =>
    (fields_A (fam M σ Pa κx Jt n ω) rfl).2.2.2.2.1
  have hPpt : ∀ ω, (fam M σ Pa κx Jt n ω).P = M.pt := fun ω =>
    (fields_A (fam M σ Pa κx Jt n ω) rfl).2.2.1
  -- ell ≤ 12 L2
  have hell12 : Real.logb 2 ((M.F.m : ℝ) * M.F.c) ≤ 12 * M.L2 := by
    have h1 := M.log_card_le hNup hm2
    rw [M.card_Φ, M.log_m_eq] at h1
    push_cast at h1
    unfold Real.logb
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    linarith
  -- (6.2)'s hypotheses
  have H : HypEq6_2 (fam M σ Pa κx Jt n) Pa q Cq Cv C8 n dExp M.L2 (ε52 * M.L2) ((1 + dExp) / 2)
      (η * M.L2) (12 * M.L2) s x :=
    { hH := hH
      hPa := fun ω => rfl
      hCq := hCq
      hCv := hCv
      hC8 := hC8
      hq := hq0
      hδ := hδK0
      hC := by linarith
      hb := hb1
      h52 := fun ω => R_eq5_2_A (fam M σ Pa κx Jt n ω) rfl h52
      hC43a := fun ω g => Theta_le_aSum_A (fam M σ Pa κx Jt n ω) rfl hnU g
      hC43b := fun ω => by
        show ∑ g, (fam M σ Pa κx Jt n ω).μ g * (fam M σ Pa κx Jt n ω).model.aSum n g ≤ _
        rw [EaSum_A (fam M σ Pa κx Jt n ω) rfl hnU]
        exact hJE
      hellMax := fun ω g => (ell_le_tree M (fam M σ Pa κx Jt n ω) (hμ ω) n g).trans hell12
      hellMax0 := by positivity
      hx := hx0
      hd0 := hd0.le
      hd1 := hd
      hdq := hdq
      hL := hL2
      ha0 := by linarith
      hE52 := by positivity
      heps := by positivity
      hc1 := hc1
      hc2 := hc2 }
  have hRd' : ∀ ω, ∃ R : (fam M σ Pa κx Jt n ω).model.RData q Cq Cv C8,
      R.rr = (fam M σ Pa κx Jt n ω).rr := fun ω => hRd ω (hH ω)
  choose Rd hRr using hRd'
  -- E Σ_sel D and E #sel
  have hDselEq := avgDsel_fam M σ Pa κx Jt n hδK0 hR
  have hNsel0 := Nsel_le n (fam M σ Pa κx Jt n (fun _ => ⟨0, hR⟩))
  have hDselCs : avg w (fun ω => Dsel (fam M σ Pa κx Jt n ω) n) ≤ Cs * W := by
    rw [hDselEq]
    calc D * Nsel (fam M σ Pa κx Jt n (fun _ => ⟨0, hR⟩)) n ≤ D * (Cs * (M.L2 / σ.K)) :=
          mul_le_mul_of_nonneg_left (hNsel0.trans hnCs) hD0.le
      _ = Cs * W := by rw [hW]; ring
  have hNselAvg : avg w (fun ω => Nsel (fam M σ Pa κx Jt n ω) n) ≤ n :=
    avg_le_const hw hw1 fun ω => Nsel_le n _
  have hsel : g0 / 2 * W ≤ avg w (fun ω => Dsel (fam M σ Pa κx Jt n ω) n) := by
    rw [hDselEq]
    have h1 := hsc M σ (fam M σ Pa κx Jt n (fun _ => ⟨0, hR⟩)) rfl (by omega) n hnU
    have h2 : g0 / 2 * (M.L2 / σ.K) ≤ Nsel (fam M σ Pa κx Jt n (fun _ => ⟨0, hR⟩)) n := by
      linarith
    calc g0 / 2 * W = D * (g0 / 2 * (M.L2 / σ.K)) := by rw [hW]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hD0.le
  -- (6.3): E(v + z) ≤ C_v' W
  set Cv' := (1 + 2 / (1 - dExp)) * (1 + 2 * Cs) * (Pa.Cc + 1) with hCv'
  have hC11 : 0 ≤ (1 + 2 / (1 - dExp)) * (1 + 2 * Cs) := by
    have : 0 < 1 - dExp := by linarith
    positivity
  have hEvz : avg w (fun ω => Ev (fam M σ Pa κx Jt n ω) n) +
      avg w (fun ω => Ez (fam M σ Pa κx Jt n ω) n) ≤ Cv' * W := by
    have h63 := eq6_3 hw hw1 H Rd hRr Cs W hCs hW0.le hDselCs
    have hin : Pa.Cc * W + (dExp - 1 / q) * ((1 + dExp) / 2 * M.L2 + η * M.L2) +
        err_eq6_1 Pa.b0 n + errB q Cq Cv C8 n +
        err_eq6_2 dExp (ε52 * M.L2) (12 * M.L2) s x (η * M.L2) ≤ (Pa.Cc + 1) * W := by
      have e : (Pa.Cc + 1) * W = Pa.Cc * W + (η1 + 3 * τ) * W + (1 - (η1 + 3 * τ)) * W := by ring
      have e2 : (η1 + 3 * τ) * W = η1 * W + 3 * (τ * W) := by ring
      have h0 : 0 ≤ (1 - (η1 + 3 * τ)) * W := mul_nonneg (by linarith) hW0.le
      rw [e, e2]
      linarith
    calc _ ≤ _ := h63
      _ ≤ (1 + 2 / (1 - dExp)) * (1 + 2 * Cs) * ((Pa.Cc + 1) * W) :=
          mul_le_mul_of_nonneg_left hin hC11
      _ = Cv' * W := by rw [hCv']; ring
  -- Lemma 5.3
  have hbd := Choices.hbd_L53 (treeInput M σ) Pa (ks Pa κx) Jt n hδK0 hR hCc0 hJt hA 0 (ks_zero Pa κx)
    (nd := Jt) (n := n) le_rfl le_rfl hH
  have hL53 := Lemma5_3.hL53 hw H (fun ω => hrposS M σ _ rfl) hC12 hch hb0 Jt
    (fun ω l _ g _ => hdep ω (H.hH ω) l g) _ hbd
  -- (6.8)
  set ct := min 1 (-Real.logb 2 (1 - σ.lam0)) with hct_def
  set ctK := 3 * (((σ.K / 2 : ℕ) : ℝ) * ct) with hctK
  have hshort : ∀ ω g, ∑ l ∈ range n, (if (fam M σ Pa κx Jt n ω).selected l g ∧
      (fam M σ Pa κx Jt n ω).model.al (l + 1) g < ctK / 3 then (1 : ℝ) else 0) ≤ 1 := by
    intro ω g
    have e : ctK / 3 = ((σ.K / 2 : ℕ) : ℝ) * ct := by rw [hctK]; ring
    rw [e]
    exact hshS M σ _ rfl (by omega) n g
  set eNear : (Fin n → Fin Pa.nR) → ℝ := fun ω => ∑ g, (fam M σ Pa κx Jt n ω).μ g *
    ∑ l ∈ range n, (if Proc.Over (H.hH ω) l g ∧
      ¬ Lemma6_3.farLab ((fam M σ Pa κx Jt n ω).recOf l g).lab then
        (fam M σ Pa κx Jt n ω).Dsc l g else 0) with heNear
  have hEq6_8' := hEq6_8 hw hw1 H Rd hRr c2 c3 c5 αE ctK hc5 hc3.le hαE hc2p.le hct hthr
    (fun ω => hL55 ω (hH ω)) (fun ω => hDisp ω (H.hH ω)) hshort eNear (fun _ => 2 * n)
    (fun ω => le_rfl) (fun ω => Lemma6_3.small_classes_le (H.hH ω) hδK0.le n)
  -- the error of (6.8)
  have hnearAvg : avg w eNear ≤ (3 * Choices.Kgrid Pa.κ Pa.Cc Jt Pa.J / (Pa.Cc - 1)) * (Cs * W) := by
    have h1 := hnearS (treeInput M σ) Pa (ks Pa κx) Jt n hδK0 hR (by linarith) hJt 1 (ks_one Pa κx)
      hκ0 hκ1 (n := n) le_rfl hH (fun ω l g => hdep ω (hH ω) l g)
    have hK0 : 0 ≤ 3 * Choices.Kgrid Pa.κ Pa.Cc Jt Pa.J / (Pa.Cc - 1) := by
      have := Choices.Kgrid_nonneg hκ0 hκ1 hCc0 Jt Pa.J
      have : 0 < Pa.Cc - 1 := by linarith
      positivity
    calc avg w eNear ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left hDselCs hK0
  have he6_8 : avg w (fun ω => Lemma6_3.err_eq6_8 q (max Cq 1) c3 c5 αE ctK Pa.Cc Pa.δK n (eNear ω)
      (2 * n) (Ev (fam M σ Pa κx Jt n ω) n + Ez (fam M σ Pa κx Jt n ω) n + n / Real.log 2)) ≤
      4 * τ * W := by
    rw [avg_err_eq6_8 hw1, avg_const hw1, avg_add, avg_add, avg_const hw1]
    unfold Lemma6_3.err_eq6_8
    have hcoef : 0 ≤ c3 / 2 * Pa.Cc := by positivity
    have hcoef2 : 0 ≤ c3 / 2 * Pa.Cc * Pa.δK * (4 / αE) * (6 / ctK) := by positivity
    have k1 := mul_le_mul_of_nonneg_left hnearAvg hcoef
    have k2 := mul_le_mul_of_nonneg_left hEvz hcoef2
    have k3 : c3 / 2 * Pa.Cc * ((3 * Choices.Kgrid Pa.κ Pa.Cc Jt Pa.J / (Pa.Cc - 1)) * (Cs * W)) ≤
        τ * W := by
      have := mul_le_mul_of_nonneg_right he4c hW0.le
      linarith [show c3 / 2 * Pa.Cc * ((3 * Choices.Kgrid Pa.κ Pa.Cc Jt Pa.J / (Pa.Cc - 1)) *
        (Cs * W)) = c3 / 2 * Pa.Cc * (3 * Choices.Kgrid Pa.κ Pa.Cc Jt Pa.J / (Pa.Cc - 1)) * Cs * W
        from by ring]
    have k4 : c3 / 2 * Pa.Cc * Pa.δK * (4 / αE) * (6 / ctK) * (Cv' * W) ≤ τ * W := by
      have := mul_le_mul_of_nonneg_right he4d hW0.le
      rw [hctK] at this ⊢
      linarith [show c3 / 2 * Pa.Cc * Pa.δK * (4 / αE) * (6 / (3 * (((σ.K / 2 : ℕ) : ℝ) * ct))) *
        (Cv' * W) = c3 / 2 * Pa.Cc * Pa.δK * (4 / αE) * (6 / (3 * (((σ.K / 2 : ℕ) : ℝ) * ct))) *
        Cv' * W from by ring]
    have hexp : n * ((1 / q) * Real.logb 2 (max Cq 1) + c5) + c3 / 2 * Pa.Cc * (Pa.δK +
        avg w eNear + 2 * n + Pa.δK * ((4 / αE) * (1 + (6 / ctK) *
          (avg w (fun ω => Ev (fam M σ Pa κx Jt n ω) n) +
            avg w (fun ω => Ez (fam M σ Pa κx Jt n ω) n) + n / Real.log 2)))) =
        n * ((1 / q) * Real.logb 2 (max Cq 1) + c5) +
        c3 / 2 * Pa.Cc * (Pa.δK + 2 * n + Pa.δK * ((4 / αE) * (1 + (6 / ctK) * (n / Real.log 2))))
        + c3 / 2 * Pa.Cc * avg w eNear
        + c3 / 2 * Pa.Cc * Pa.δK * (4 / αE) * (6 / ctK) *
          (avg w (fun ω => Ev (fam M σ Pa κx Jt n ω) n) +
            avg w (fun ω => Ez (fam M σ Pa κx Jt n ω) n)) := by ring
    rw [hexp]
    linarith
  -- (6.10) and the lower bound
  have herr : err_eq6_2 dExp (ε52 * M.L2) (12 * M.L2) s x (η * M.L2) + dExp * err_eq6_1 Pa.b0 n +
      (((3 : ℕ) : ℝ) * Choices.Kgrid (ks Pa κx 0) Pa.Cc Jt Pa.J *
          avg w (fun ω => Dsel (fam M σ Pa κx Jt n ω) n) +
        (2 + 2 * Real.logb 2 C12) * avg w (fun ω => Nsel (fam M σ Pa κx Jt n ω) n)) +
      avg w (fun ω => Lemma6_3.err_eq6_8 q (max Cq 1) c3 c5 αE ctK Pa.Cc Pa.δK n (eNear ω)
        (2 * n) (Ev (fam M σ Pa κx Jt n ω) n + Ez (fam M σ Pa κx Jt n ω) n + n / Real.log 2)) +
      n * Real.logb 2 Cv ≤ η2 * W := by
    have hKg : 0 ≤ Choices.Kgrid (ks Pa κx 0) Pa.Cc Jt Pa.J := by
      rw [ks_zero]
      exact Choices.Kgrid_nonneg (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)
        hCc0 Jt Pa.J
    have hl1 : 0 ≤ 2 + 2 * Real.logb 2 C12 := by
      have := Real.logb_nonneg (b := 2) (by norm_num) hC12
      linarith
    have k1 : ((3 : ℕ) : ℝ) * Choices.Kgrid (ks Pa κx 0) Pa.Cc Jt Pa.J *
        avg w (fun ω => Dsel (fam M σ Pa κx Jt n ω) n) ≤ τ * W := by
      rw [ks_zero]
      rw [ks_zero] at hKg
      have a := mul_le_mul_of_nonneg_left hDselCs (show (0 : ℝ) ≤ 3 * Choices.Kgrid (2 / Pa.A) Pa.Cc Jt Pa.J
        by positivity)
      have b := mul_le_mul_of_nonneg_right he3a hW0.le
      have e : 3 * Choices.Kgrid (2 / Pa.A) Pa.Cc Jt Pa.J * (Cs * W) =
          3 * Choices.Kgrid (2 / Pa.A) Pa.Cc Jt Pa.J * Cs * W := by ring
      push_cast
      linarith
    have k2 := mul_le_mul_of_nonneg_left hNselAvg hl1
    have k3 : dExp * err_eq6_1 Pa.b0 n ≤ err_eq6_1 Pa.b0 n :=
      mul_le_of_le_one_left (err_eq6_1_nonneg Pa.b0 n) hd.le
    have k4 := mul_le_mul_of_nonneg_right hτη hW0.le
    have hsum := add_le_add (add_le_add (add_le_add (add_le_add he1 (k3.trans he2))
      (add_le_add k1 (k2.trans he3b))) he6_8) he5
    linarith
  have hpt : ∀ ω p, (∑ g' ∈ univ.filter (fun g' => (fam M σ Pa κx Jt n ω).P g' = p),
      (fam M σ Pa κx Jt n ω).μ g') * 2 ^ ((1 - (1 - (1 + dExp) / 2) / 2) * M.L2) ≤
        2 ^ (-Pa.δK) := by
    intro ω p
    have h1 := pt_mass_le M (fam M σ Pa κx Jt n ω) (hμ ω) (hPpt ω) p
    have h2 : (0 : ℝ) ≤ 2 ^ ((1 - (1 - (1 + dExp) / 2) / 2) * M.L2) := by positivity
    exact (mul_le_mul_of_nonneg_right h1 h2).trans hpt0
  have hlow := thm2_2_lower hw hw1 H Rd hRr (c3 / 2) (g0 / 2) W _ _ η1 η2 hL53 hEq6_8' hsel hpt hCbig
    hq' herr hsmall
  -- Proposition 6.2
  have hrest : (dExp - 1 / q) * ((1 + dExp) / 2 * M.L2 + η * M.L2) + err_eq6_1 Pa.b0 n +
      errB q Cq Cv C8 n + err_eq6_2 dExp (ε52 * M.L2) (12 * M.L2) s x (η * M.L2) ≤ W := by
    have e : W = (η1 + 3 * τ) * W + (1 - (η1 + 3 * τ)) * W := by ring
    have e2 : (η1 + 3 * τ) * W = η1 * W + 3 * (τ * W) := by ring
    have h0 : 0 ≤ (1 - (η1 + 3 * τ)) * W := mul_nonneg (by linarith) hW0.le
    have h1 := hq'
    linarith
  have hup := Prop6_2.prop6_2_final M σ Pa (ks Pa κx) Jt n (show 1 ≤ Pa.A by linarith) hδK0 hR
    (show 1 ≤ Pa.Cc by linarith) (n := n) (J := Jt) le_rfl le_rfl hJt
    (fun ω l g => hdep ω _ l g) 2 hκx0 hκx1 hoK (by omega) hα0 hα1 hgg0 hgg hlam hlam' hCl hB he
    he' hBK hδν hΛ₀Λ hΛ hP hε31 hCB H Rd hRr hCs hDselCs hrest (W := W) (Ncal := M.L2 / σ.K) rfl
    (by positivity) hnCs (by rw [ks_two]; push_cast; exact hu1) hu2 hu3 hu4 hu5 hu6
  -- the contradiction
  have : (1 - dExp) * (g0 / 2) / 2 * W ≤ ζ * W := hlow.trans hup
  have := mul_lt_mul_of_pos_right hζ hW0
  linarith

end Thm2_2
end Halving
