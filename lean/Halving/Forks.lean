module

public import Halving.Forks.Siblings

/-!
# §4.2: Lemma 4.2 and Corollary 4.3 from the activity, (2.1) and Lemma 4.1

The hypotheses of Lemma4_2Data are derived, for every choice of representatives, from the
activity of slope intervals with (2.1) (ActData) and from the neighbouring-rank comparison
followed by Lemma 4.1 on disjoint subintervals (Lemma4_1Int).  The hypothesis Lemma4_1Win is
kept in the statements; the present proof does not use it.
-/

@[expose] public section

namespace Halving.Forks

open Finset Real

/-- Lemma 4.2, (4.3), from the activity, (2.1) and Lemma 4.1. -/
theorem lemma4_2_geom (p : ℝ) (hp : 1 < p) (CA : ℝ → ℝ) (CI CL : ℝ → ℕ → ℝ)
    (hCL : ∀ ξ b1, 0 ≤ CL ξ b1) {η : ℝ} (hη : 0 < η) :
    ∃ l : ℝ, 0 < l ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ L0 : ℝ, ∀ {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      (C : FlagConfig Φ) (b : ℝ) (G : ActData C p CA b), 0 < b →
      C.Lemma4_1Win G.act b CL → FlagConfig.Lemma4_1Int G.act CI →
      Real.log (1 / b) ≤ (1 / p + δ) * Real.log C.m →
      Real.log (Fintype.card Φ) ≤ 12 * Real.log C.m →
      L0 ≤ Real.log C.m →
      C.RR l (Real.exp (-((1 + 1 / p) / 2 * Real.log C.m))) ≤
        η * (Fintype.card Φ * Real.log C.m) := by
  obtain ⟨l, hl, δ, hδ, L0, h6⟩ := lemma4_2 p hp CA
    (fun ξ => (max (CI (ξ / (1 + ξ)) 8) 1) ^ (1 + ξ) + 2) hη
  refine ⟨l, hl, δ, hδ, L0, ?_⟩
  intro Φ _ _ C b G hb _hW hI hbL hN hL0
  have hp0 : 0 < p := by linarith
  exact h6 C (C.lemma4_2data G hb hp0 (fun ω hω ξ hξ =>
    (C.withRep ω hω).hypB_of_lemma4_1 (G.withRep ω hω) hb hI hξ)) hbL hN hL0

/-- Corollary 4.3 from the activity, (2.1) and Lemma 4.1. -/
theorem cor4_3_geom (p : ℝ) (hp : 1 < p) (CA : ℝ → ℝ) (CI CL : ℝ → ℕ → ℝ)
    (hCL : ∀ ξ b1, 0 ≤ CL ξ b1) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L0 : ℝ, ∀ {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      (C : FlagConfig Φ) (b : ℝ) (G : ActData C p CA b) (Np : ℕ) (pt : Φ → Fin Np), 0 < b →
      C.Lemma4_1Win G.act b CL → FlagConfig.Lemma4_1Int G.act CI →
      0 < Np → (∀ f g, C.win f = C.win g → pt f = pt g → f = g) → b = C.F / Np →
      Real.log (1 / b) ≤ (1 / p + δ) * Real.log C.m →
      Real.log (Fintype.card Φ) ≤ 12 * Real.log C.m →
      L0 ≤ Real.log C.m →
      ∀ hτ : 1 ≤ Real.exp (-((1 + 1 / p) / 2 * Real.log C.m)) * Fintype.card Φ,
        (1 + 1 / p) / 2 * Real.log C.m * Fintype.card Φ ≤ C.SE hτ ∧
        C.SE hτ ≤ ((1 + 1 / p) / 2 + η) * Real.log C.m * Fintype.card Φ ∧
        ((1 + 1 / p) / 2 - 1 / p - η) * Real.log C.m * Fintype.card Φ ≤ C.SEP hτ pt := by
  obtain ⟨δ, hδ, L0, h17⟩ := FlagConfig.cor4_3 p hp CA
    (fun ξ => (max (CI (ξ / (1 + ξ)) 8) 1) ^ (1 + ξ) + 2) hη
  refine ⟨δ, hδ, L0, ?_⟩
  intro Φ _ _ C b G Np pt hb _hW hI hNp hinj hbF hbL hN hL0 hτ
  have hp0 : 0 < p := by linarith
  exact h17 C (C.lemma4_2data G hb hp0 (fun ω hω ξ hξ =>
    (C.withRep ω hω).hypB_of_lemma4_1 (G.withRep ω hω) hb hI hξ)) Np pt hNp hinj hbF hbL hN hL0 hτ

end Halving.Forks
