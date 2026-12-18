module

public import Halving.Prop6_2.Defs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace HorizInfo

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

def updS (π : Proc N Φ C) (l : ℕ) (s : Fin π.nR) : Proc N Φ C :=
  { π with θ := fun l' h => ((π.θ l' h).1, (π.θ l' h).2.1, if l' = l then s else (π.θ l' h).2.2) }

structure SameShift (l : ℕ) (π₁ π₂ : Proc N Φ C) : Prop where
  input : π₁.toInput = π₂.toInput
  params : π₁.toParams = π₂.toParams
  recs : π₁.RecF l = π₂.RecF l
  shx : ∀ h, ((π₁.θ l h).1 : ℕ) = ((π₂.θ l h).1 : ℕ)
  shy : ∀ h, ((π₁.θ l h).2.1 : ℕ) = ((π₂.θ l h).2.1 : ℕ)
structure SameUpTo (l : ℕ) (π₁ π₂ : Proc N Φ C) : Prop extends SameShift l π₁ π₂ where
  sc : ∀ h, ((π₁.θ l h).2.2 : ℕ) = ((π₂.θ l h).2.2 : ℕ)

def SegInv (l : ℕ) (G : Proc N Φ C → ℝ) : Prop := ∀ π₁ π₂, SameUpTo l π₁ π₂ → G π₁ = G π₂
structure Avg {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (Lmax : ℕ) : Prop where
  nonneg : ∀ θ, 0 ≤ pθ θ
  total : ∑ θ, pθ θ = 1
  input : ∀ θ θ', (π θ).toInput = (π θ').toInput
  params : ∀ θ θ', (π θ).toParams = (π θ').toParams
  resample : ∀ l < Lmax, ∀ G : Proc N Φ C → ℝ, SegInv l G →
    ∑ θ, pθ θ * G (π θ) =
      ∑ θ, pθ θ * ∑ s : Fin (π θ).nR, Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) * G (updS (π θ) l s)

section Sums
variable {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (hH : ∀ θ, (π θ).Hyp)

def Hsum (Lmax Jmax : ℕ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, ∑ j ∈ range Jmax, hw (hH θ) l g j

def Hbad (Lmax Jmax : ℕ) (D : Θ → ℕ → Φ → ℕ → Prop) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, ∑ j ∈ range Jmax,
    if D θ l g j then hw (hH θ) l g j else 0

def EDsel (Lmax : ℕ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax,
    if (π θ).selected l g then (π θ).Dsc l g else 0

def ENsel (Lmax : ℕ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, if (π θ).selected l g then (1 : ℝ) else 0

end Sums

def vInfo (π : Proc N Φ C) (l : ℕ) (g : Φ) : ℝ :=
  -Real.logb 2
    ((∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
        π.vOf l g' = π.vOf l g), π.μ g') /
      ∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g), π.μ g')

def Ev {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (Lmax : ℕ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, vInfo (π θ) l g
end HorizInfo
end Halving
