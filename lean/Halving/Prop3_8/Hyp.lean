module

public import Halving.Process.TreeInputLink
public import Halving.Lemma6_1.RandomChoices
public import Halving.Lemma6_1
public import Halving.Lemma6_3
public import Halving.Lemma6_3.OtherLeaves
public import Halving.Lemma6_3.Dispersed
public import Halving.Lemma6_3.Lemma6_2
public import Halving.Prop3_7.RandomChoices

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Prop3_8

open Finset Process SlopeTree TreeInput Filter

def HGood : Prop :=
  ∀ (lam0 α γ : ℝ) (r0 : ℕ), 0 < lam0 → lam0 < 1 → 0 < α → 0 < γ →
  ∃ αE γE : ℝ, 0 < αE ∧ αE ≤ 1 ∧ 0 < γE ∧
    ∀ (M : TreeModel) (σ : SegPar), σ.lam0 = lam0 → σ.α = α → σ.γ = γ → σ.r0 = r0 →
      Lemma6_3.HypGoodPos (treeInput M σ) αE γE

def DepthStmt : Prop :=
  ∀ (M : TreeModel) (A : ℝ), 1 ≤ A → ∃ ND : ℕ, ∀ (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)),
    π.toInput = treeInput M σ → π.A = A → 1 ≤ π.b0 → ∀ (hH : π.Hyp) (l : ℕ) (g : M.Φ),
      Proc.leafDepth hH l g ≤ ND

def NextSegStmt : Prop :=
  ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ →
    ∀ (n : ℕ) (g : M.Φ),
      ∑ l ∈ range n, (if π.selected l g ∧ π.model.al (l + 1) g < -Real.logb 2 (1 - σ.lam0) * σ.K
        then (1 : ℝ) else 0) ≤ 1

def RposStmt : Prop :=
  ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ → π.Rpos

def PathsStmt : Prop :=
  ∃ C12 : ℝ, 1 ≤ C12 ∧ ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)),
    π.toInput = treeInput M σ → Lemma6_1.R_paths_eq5_3 π.x π.y π.r C12

def L62Stmt : Prop :=
  dExp < 1 → ∃ c2 : ℝ, 0 < c2 ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ c3 : ℝ, 0 < c3 ∧
    ∀ q : ℝ, 1 / dExp < q → q ≤ 1 / dExp + 1 → ∃ c5 : ℝ, 0 ≤ c5 ∧
      ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ →
        π.Hyp → Lemma6_3.HypL62 π q c2 c3 c5 α
def NearStmt : Prop :=
  ∀ {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (I : Input N Φ C) (Pa : Params)
    {m : ℕ} (κs : Fin m → ℝ) (Jt L : ℕ) [NeZero L],
    0 < Pa.δK → 1 ≤ Pa.nR → 1 < Pa.Cc → Jt ≤ Pa.J → ∀ i : Fin m, κs i = Pa.κ → 0 < Pa.κ →
    Pa.κ ≤ 1 / 2 → ∀ {n : ℕ}, n ≤ L → ∀ (hH : ∀ ω, (Choices.choiceFam I Pa L ω).Hyp),
    (∀ ω l g, Proc.leafDepth (hH ω) l g ≤ Jt) →
      Packing.avg (Choices.wθ L Pa.δK) (fun ω => ∑ g, (Choices.choiceFam I Pa L ω).μ g *
        ∑ l ∈ range n, (if Proc.Over (hH ω) l g ∧
          ¬ Lemma6_3.farLab ((Choices.choiceFam I Pa L ω).recOf l g).lab then
            (Choices.choiceFam I Pa L ω).Dsc l g else 0)) ≤
        (m * Choices.Kgrid Pa.κ Pa.Cc Jt Pa.J / (Pa.Cc - 1)) *
          Packing.avg (Choices.wθ L Pa.δK) (fun ω => Packing.Dsel (Choices.choiceFam I Pa L ω) n)

def EvStmt : Prop :=
  ∀ {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (π : Proc N Φ C) (l : ℕ) (g : Φ),
    HorizInfo.vInfo π l g = π.model.vl l g

end Prop3_8
end Halving
