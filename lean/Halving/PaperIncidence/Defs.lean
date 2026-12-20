module

public import Halving.Prop7_1.Defs

@[expose] public section

noncomputable section

open Classical Finset

namespace Halving
namespace PaperIncidence

variable {Ω : Type} [Fintype Ω]

variable (σ : Ω → ℝ) (x y S : Ω → ℝ) (n : Ω → ℕ) (balanced : ℕ → ℤ → Prop)

abbrev point (f : Ω) : ℝ × ℝ := (x f, y f)

def good (α γ : ℝ) (r₀ i : ℕ) (f : Ω) : Prop :=
  balanced i (Prop7_1.scell S i f) ∧ ∃ kL kR : ℤ,
    kL / 2 ^ (r₀ - 1) = 2 * Prop7_1.scell S i f ∧
    kR / 2 ^ (r₀ - 1) = 2 * Prop7_1.scell S i f + 1 ∧
    α * Covariance.mass σ {f' | point x y f' = point x y f ∧
      Prop7_1.scell S i f' = Prop7_1.scell S i f} ≤
      Covariance.mass σ {f' | point x y f' = point x y f ∧ Prop7_1.scell S (i + r₀) f' = kL} ∧
    α * Covariance.mass σ {f' | point x y f' = point x y f ∧
      Prop7_1.scell S i f' = Prop7_1.scell S i f} ≤
      Covariance.mass σ {f' | point x y f' = point x y f ∧ Prop7_1.scell S (i + r₀) f' = kR} ∧
    γ * 2 ^ r₀ ≤ (kR : ℝ) - kL - 1

def goodPositions (α γ : ℝ) (r₀ : ℕ) (f : Ω) : Finset ℕ :=
  (range (n f)).filter (fun i => good σ x y S balanced α γ r₀ i f)

def satisfiesCover (α γ : ℝ) (r₀ B : ℕ) (ν Λ : ℝ) (K : ℕ) (f : Ω) (a : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ Λ * K ∧
    ∀ E : Finset ℕ, (∀ p ∈ E, p + B ≤ n f) → (∀ p ∈ E, ∀ p' ∈ E, p < p' → p + B ≤ p') →
      a ≤ E.card * ((B : ℝ) + 4 * Real.logb 2 B) + ν * K +
        Λ * (((goodPositions σ x y S n balanced α γ r₀ f).filter
          (fun i => ∀ p ∈ E, ¬ (p ≤ i ∧ i < p + B))).card)

end PaperIncidence
end Halving
