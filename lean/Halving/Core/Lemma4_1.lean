module

public import Halving.Core.Lemma4_1Proof

@[expose] public section

namespace Halving

open Finset

theorem lemma4_1_sparse {ξ : ℝ} (hξ : 0 < ξ) (b₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : TSys ι n),
      T.Valid → T.FixedRank → ∀ s₀ x₀ y₀ : ℝ,
      (DyadicMult (fun t => T.s t - s₀) b₁ ∨ DyadicMult (fun t => T.a t - T.s t * x₀ + y₀) b₁) →
      T.adjDistSum ≤ C * (n : ℝ) ^ ξ * T.mass univ :=
  lemma4_1_sparse_main hξ b₁

end Halving
