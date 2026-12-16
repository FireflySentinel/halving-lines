module

public import Halving.Core.Lemma4_1Proof

/-!
# Lemma 4.1 (sparse sampling)

The definitions `BandMult`, `TSys.adjDistSum` and the proof (following the paper: the first
alternative is reduced to the second, which is then proved) are in
`Halving/Core/Lemma4_1Proof.lean`.
-/

@[expose] public section

namespace Halving

open Finset

/-- **Lemma 4.1**: with dyadic-band multiplicity at most `b₁` either of `s - s₀` or of
`a(s) - s x₀ + y₀`, the consecutive distances sum to at most `C_{ξ,b₁} M^ξ W`. -/
theorem lemma4_1_sparse {ξ : ℝ} (hξ : 0 < ξ) (b₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : TSys ι n),
      T.Valid → T.FixedRank → ∀ s₀ x₀ y₀ : ℝ,
      (BandMult (fun t => T.s t - s₀) b₁ ∨ BandMult (fun t => T.a t - T.s t * x₀ + y₀) b₁) →
      T.adjDistSum ≤ C * (n : ℝ) ^ ξ * T.mass univ :=
  lemma4_1_sparse_main hξ b₁

example : type_of% @lemma4_1_sparse := @lemma4_1_sparse_main

end Halving
