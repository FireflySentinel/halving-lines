import Halving.Process.TreeInputLink
import Halving.Lemma5_3.RandomChoices
import Halving.Lemma5_3
import Halving.Lemma6_3
import Halving.Lemma6_3.OtherLeaves
import Halving.Lemma6_3.Dispersed
import Halving.Lemma6_3.Lemma5_5
import Halving.Prop6_2.RandomChoices

/-!
# Proof of Theorem 2.2: the statements used by the final contradiction

This file only contains definitions (propositions).

* The explicit hypotheses of `dExp_eq_one_of` (proved in `Halving/Process/TreeInputGood.lean` and
  `Halving/Lemma6_3/ShortSegments.lean`):
  - `HGood`: the good position after a selected segment (`Lemma6_3.HypGoodPos`) on the inputs
    `TreeInput.treeInput`;
  - `H_eq6_8`: (6.8) (Lemma 6.3) for a family satisfying `Packing.HypEq6_2`, in the form of
    `Lemma6_3.h_eq6_8_family'`, with the hypothesis on the short segments in the form `hshort` below
    (at most one selected segment of a path is followed by a segment of angle information
    `< c_t K / 3`).
* The statements proved in the files `Halving/Thm2_2/*.lean` (`DepthStmt`, `SelCountStmt`,
  `ShortStmt`, `RposStmt`, `PathsStmt`, `L55Stmt`, `NearStmt`, `EvStmt`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Thm2_2

open Finset Process SlopeTree TreeInput Filter

/-! ## The explicit hypotheses of `dExp_eq_one_of` -/

/-- **The good position after a selected segment on the inputs of the tree models**
(`Lemma6_3.HypGoodPos`, §6.4), with constants depending only on `λ₀, α, γ, r₀`. -/
def HGood : Prop :=
  ∀ (lam0 α γ : ℝ) (r0 : ℕ), 0 < lam0 → lam0 < 1 → 0 < α → 0 < γ →
  ∃ αE γE : ℝ, 0 < αE ∧ αE ≤ 1 ∧ 0 < γE ∧
    ∀ (M : TreeModel) (σ : SegPar), σ.lam0 = lam0 → σ.α = α → σ.γ = γ → σ.r0 = r0 →
      Lemma6_3.HypGoodPos (treeInput M σ) αE γE

/-- **(6.8) (Lemma 6.3) for a family** in the form of `Lemma6_3.h_eq6_8_family'`, with the hypothesis on
the short segments `hshort`: on every path at most one selected segment is followed by a segment
with angle information `a_{l+1} < c_t K/3`. -/
def H_eq6_8 : Prop :=
  ∀ {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] {Θ : Type} [Fintype Θ]
    {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {q Cq Cv C8 d L E52 a0 epsC43 ellMax s x : ℝ}
    (H : Packing.HypEq6_2 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr)
    (c2 c3 c5 α ctK : ℝ) (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2)
    (hctK : 0 < ctK) (hthr : c2 * (Pa.Cc * Pa.δK / 2) < ctK / 6)
    (hL55 : ∀ θ, Lemma6_3.HypL55 (π θ) q c2 c3 c5 α)
    (hDisp : ∀ θ, Lemma6_3.HypDisp (π θ) (H.hH θ) α)
    (hshort : ∀ θ g, ∑ l ∈ range n, (if (π θ).selected l g ∧ (π θ).model.al (l + 1) g < ctK / 3
      then (1 : ℝ) else 0) ≤ 1)
    (eNear eSmall : Θ → ℝ)
    (hNear : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ ¬ Lemma6_3.farLab ((π θ).recOf l g).lab then (π θ).Dsc l g
        else 0) ≤ eNear θ)
    (hSmall : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ Lemma6_3.classMass (π θ) l g < (2 : ℝ) ^ (-(2 * (π θ).Dsc l g))
        then (π θ).Dsc l g else 0) ≤ eSmall θ),
    (1 / q) * Packing.avg w (fun θ => Packing.Et (π θ) n)
        + (c3 / 2) * Pa.Cc * Packing.avg w (fun θ => Packing.Dover (H.hH θ) n)
        - Packing.avg w (fun θ => Lemma6_3.err_eq6_8 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ)
            (eSmall θ) (Packing.Ev (π θ) n + Packing.Ez (π θ) n + n / Real.log 2))
      ≤ Packing.avg w (fun θ => Packing.Ang (π θ) n)

/-! ## Statements proved in `Halving/Thm2_2/*.lean` -/

/-- **The tree models with the bounds `α ≤ 1/2`, `γ < 1`, `r₀ ≥ 1`** of their constants (`SlopeTree.treeModels_exist`, whose
proof chooses `α = α₁/2^{n+1}`, `γ = 1/2^n`, `r₀ = n`), with the hypothesis `GeomHyp` supplied by
`geomHyp_holds`; these bounds are needed by Proposition 3.1 (`Prop6_2.exists_P31Concl`). -/
def TreeModelsStmt : Prop :=
  dExp < 1 →
    ∃ (lam0 α γ g0 g1 : ℝ) (r0 : ℕ),
        0 < lam0 ∧ lam0 < 1 ∧ 0 < α ∧ 0 < γ ∧ 0 < g0 ∧ 0 < g1 ∧ α ≤ 1 / 2 ∧ γ < 1 ∧ 1 ≤ r0 ∧
        ∃ (M : ℕ → TreeModel) (m1 : ℕ),
          (∀ m, m1 ≤ m → (M m).F.m = m ∧ m ^ 10 ≤ (M m).N ∧ (M m).N ≤ 2 * m ^ 10) ∧
          (∀ m, 2 ≤ (M m).F.m ∧ (M m).N ≤ 2 * (M m).F.m ^ 10) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
            ((M m).F.m : ℝ) ^ (-(dExp + ε)) ≤ (M m).F.b ∧
              (M m).F.b ≤ ((M m).F.m : ℝ) ^ (-(dExp - ε))) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ (I : Set ℝ), I.OrdConnected →
            ∀ (U : Finset (Fin (M m).N)) (E : Finset (ℕ × Fin (M m).N)),
            (∀ f ∈ E, f ∈ (M m).F.flags → (M m).F.flagSlope f ∈ I ∧ f.2 ∈ U) →
            0 < (M m).F.prob E →
            -Real.logb 2 ((M m).F.r I U) ≤ dExp * (-Real.logb 2 ((M m).F.prob E)) +
              (1 - dExp) * max (-Real.logb 2 ((M m).F.prob E) - (M m).L2) 0 + ε * (M m).L2) ∧
          (∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
            (M m).Θ ≤ (M m).T.E (fun f => ∑ i ∈ range ((M m).stop f), (M m).T.J i f) ∧
            (M m).T.E (fun f => ∑ i ∈ range ((M m).stop f), (M m).T.J i f) ≤
              (M m).Θ + η * (M m).L2 ∧
            ((1 + dExp) / 2 - dExp - η) * (M m).L2 ≤
              (M m).T.E (fun f => ∑ i ∈ range ((M m).stop f), (M m).T.infoP (M m).pt i f)) ∧
          (∀ η : ℝ, 0 < η → ∃ l : ℝ, 0 < l ∧ ∀ᶠ m : ℕ in atTop,
            (M m).T.E (fun f => ∑ i ∈ range ((M m).stop f),
              if (M m).T.sb i f < l then (M m).T.J i f else 0) ≤ η * (M m).L2) ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∀ e : ℝ, 0 < e → ∃ lam : ℝ, 0 < lam ∧ lam < lam0 ∧
              ∀ e' : ℝ, 0 < e' → ∃ Q : ℕ, ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K →
                ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∃ o < K,
                  g0 * ((M (φ m)).L2 / K) ≤
                    (M (φ m)).T.E ((M (φ m)).nsel lam0 lam α γ r0 K Q B g1 e e' o)

/-- **The depth of the leaves is bounded** independently of the shifts, the scales and the
precision `J` of the process (the points are distinct, the root sides are at most `2` and `4A`). -/
def DepthStmt : Prop :=
  ∀ (M : TreeModel) (A : ℝ), 1 ≤ A → ∃ ND : ℕ, ∀ (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)),
    π.toInput = treeInput M σ → π.A = A → 1 ≤ π.b0 → ∀ (hH : π.Hyp) (l : ℕ) (g : M.Φ),
      Proc.leafDepth hH l g ≤ ND

/-- **The selected segments among the first `n`** once every path ends before unit `b_n`: their
expected number is at least that of the tree model (`M.nsel`) minus one. -/
def SelCountStmt : Prop :=
  ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ →
    0 < σ.K → ∀ n : ℕ, (∀ g, (pth M σ g).nU ≤ bU σ.o σ.K n) →
      M.T.E (M.nsel σ.lam0 σ.lam σ.α σ.γ σ.r0 σ.K σ.Q σ.B σ.g1 σ.e σ.e' σ.o) - 1 ≤
        Packing.Nsel π n

/-- **At most one selected segment of a path is followed by a short segment**: the segment after a
selected segment is complete (angle information `≥ ⌊K/2⌋ c_t`, `seg_info_ge`) unless it is
the last one. -/
def ShortStmt : Prop :=
  ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ →
    0 < σ.K → ∀ (n : ℕ) (g : M.Φ),
      ∑ l ∈ range n, (if π.selected l g ∧ π.model.al (l + 1) g <
        ((σ.K / 2 : ℕ) : ℝ) * min 1 (-Real.logb 2 (1 - σ.lam0)) then (1 : ℝ) else 0) ≤ 1

/-- The local masses of the inputs `treeInput` are positive on the flags (`Proc.Rpos`). -/
def RposStmt : Prop :=
  ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ → π.Rpos

/-- The mark paths of Lemma 5.2 for the processes on the inputs `treeInput`. -/
def PathsStmt : Prop :=
  ∃ C12 : ℝ, 1 ≤ C12 ∧ ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)),
    π.toInput = treeInput M σ → Lemma5_3.R_paths_eq5_3 π.x π.y π.r C12

/-- Lemma 5.5 on the history cells (`Lemma6_3.HypL55`) for the processes on the inputs `treeInput`
(`p = 1/d`, `d < 1`). -/
def L55Stmt : Prop :=
  dExp < 1 → ∃ c2 : ℝ, 0 < c2 ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ c3 : ℝ, 0 < c3 ∧
    ∀ q : ℝ, 1 / dExp < q → q ≤ 1 / dExp + 1 → ∃ c5 : ℝ, 0 ≤ c5 ∧
      ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ →
        π.Hyp → Lemma6_3.HypL55 π q c2 c3 c5 α

/-- **The `𝒪`-leaves near a midline** (the first exclusion in the proof of Lemma 6.3), averaged over
the random choice: Lemma 2.6 for the chosen shifts with `κ = Pa.κ`. -/
def NearStmt : Prop :=
  ∀ {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (I : Input N Φ C) (Pa : Params)
    {m : ℕ} (κs : Fin m → ℝ) (Jt L : ℕ) [NeZero L],
    0 < Pa.δK → 1 ≤ Pa.nR → 1 < Pa.Cc → Jt ≤ Pa.J → ∀ i : Fin m, κs i = Pa.κ → 0 < Pa.κ →
    Pa.κ ≤ 1 / 2 → ∀ {n : ℕ}, n ≤ L → ∀ (hH : ∀ ω, (Choices.choiceFam I Pa κs Jt L ω).Hyp),
    (∀ ω l g, Proc.leafDepth (hH ω) l g ≤ Jt) →
      Packing.avg (Choices.wθ L Pa.δK) (fun ω => ∑ g, (Choices.choiceFam I Pa κs Jt L ω).μ g *
        ∑ l ∈ range n, (if Proc.Over (hH ω) l g ∧
          ¬ Lemma6_3.farLab ((Choices.choiceFam I Pa κs Jt L ω).recOf l g).lab then
            (Choices.choiceFam I Pa κs Jt L ω).Dsc l g else 0)) ≤
        (m * Choices.Kgrid Pa.κ Pa.Cc Jt Pa.J / (Pa.Cc - 1)) *
          Packing.avg (Choices.wθ L Pa.δK) (fun ω => Packing.Dsel (Choices.choiceFam I Pa κs Jt L ω) n)

/-- The vertical information of `HorizInfo` is the `v_l` of the segment model (for `hEv` of
Proposition 6.2). -/
def EvStmt : Prop :=
  ∀ {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (π : Proc N Φ C) (l : ℕ) (g : Φ),
    HorizInfo.vInfo π l g = π.model.vl l g

end Thm2_2
end Halving
