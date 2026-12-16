module

public import Halving.Process.TreeInputLink
public import Halving.Lemma5_3.RandomChoices
public import Halving.Lemma5_3
public import Halving.Lemma6_3
public import Halving.Lemma6_3.OtherLeaves
public import Halving.Lemma6_3.Dispersed
public import Halving.Lemma6_3.Lemma5_5
public import Halving.Prop6_2.RandomChoices

/-!
# Proof of Theorem 2.2: the statements used by the final contradiction

This file only contains definitions (propositions).

* The explicit hypothesis of `dExp_eq_one_of` (proved in `Halving/Process/TreeInputGood.lean`):
  `HGood`: the good position after a selected segment (`Lemma6_3.HypGoodPos`) on the inputs
  `TreeInput.treeInput`.
* The statements proved in `Halving/SlopeTree.lean` (`TreeModelsStmt`) and in the files
  `Halving/Thm2_2/*.lean` (`DepthStmt`, `NextSegStmt`, `RposStmt`, `PathsStmt`, `L55Stmt`, `NearStmt`,
  `EvStmt`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Thm2_2

open Finset Process SlopeTree TreeInput Filter

/-! ## The explicit hypothesis of `dExp_eq_one_of` -/

/-- **The good position after a selected segment on the inputs of the tree models**
(`Lemma6_3.HypGoodPos`, §6.4), with constants depending only on `λ₀, α, γ, r₀`. -/
def HGood : Prop :=
  ∀ (lam0 α γ : ℝ) (r0 : ℕ), 0 < lam0 → lam0 < 1 → 0 < α → 0 < γ →
  ∃ αE γE : ℝ, 0 < αE ∧ αE ≤ 1 ∧ 0 < γE ∧
    ∀ (M : TreeModel) (σ : SegPar), σ.lam0 = lam0 → σ.α = α → σ.γ = γ → σ.r0 = r0 →
      Lemma6_3.HypGoodPos (treeInput M σ) αE γE

/-! ## Statements proved in `Halving/SlopeTree.lean` and `Halving/Thm2_2/*.lean` -/

/-- **The tree models** (`SlopeTree.treeModels_exist`), with the hypothesis `GeomHyp` supplied by
`geomHyp_holds`. -/
def TreeModelsStmt : Prop :=
  dExp < 1 →
    ∃ (lam0 α γ g0 g1 Λ : ℝ) (r0 : ℕ),
      0 < lam0 ∧ lam0 < 1 ∧ 0 < α ∧ 0 < γ ∧ 0 < g0 ∧ 0 < g1 ∧ α ≤ 1 / 2 ∧ γ < 1 ∧ 1 ≤ r0 ∧
      g1 < 1 ∧ 1 ≤ Λ ∧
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
          ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K →
            ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∃ o < K,
              g0 * ((M (φ m)).L2 / K) ≤
                (M (φ m)).T.E ((M (φ m)).nsel lam0 α γ r0 K B g1 Λ o)

/-- **The depth of the leaves is bounded** independently of the shifts, the scales and the
precision `J` of the process (the points are distinct, the root sides are at most `2` and `4A`). -/
def DepthStmt : Prop :=
  ∀ (M : TreeModel) (A : ℝ), 1 ≤ A → ∃ ND : ℕ, ∀ (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)),
    π.toInput = treeInput M σ → π.A = A → 1 ≤ π.b0 → ∀ (hH : π.Hyp) (l : ℕ) (g : M.Φ),
      Proc.leafDepth hH l g ≤ ND

/-- **At most one selected segment of a path is followed by an incomplete segment**, the last one of
the path: complete segments have angle information `≥ c_t K`, `c_t = -log₂(1 - λ₀)` (§4.3). -/
def NextSegStmt : Prop :=
  ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ →
    ∀ (n : ℕ) (g : M.Φ),
      ∑ l ∈ range n, (if π.selected l g ∧ π.model.al (l + 1) g < -Real.logb 2 (1 - σ.lam0) * σ.K
        then (1 : ℝ) else 0) ≤ 1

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
