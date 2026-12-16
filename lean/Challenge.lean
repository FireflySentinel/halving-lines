import Challenge.Model
import Challenge.Defs
import Challenge.Sweep
import Challenge.DExp
import Challenge.KSetsGeom

/-!
# Planar `k`-sets and halving lines: the exponent is one

For a finite set `S` of points in the plane with no three collinear, a halving line passes through two
points of `S` and has `(|S| - 2) / 2` points of `S` strictly on each side; `Halving.h n` is the maximum
number of halving lines of an `n`-point set. A `k`-set of `S` is a `k`-element subset that a line strictly
separates from the rest of `S`, and a `k`-edge is a line through two points of `S` with exactly `k`
points of `S` on one open side. `Halving.dExp` is the critical exponent of the activity function of
rotating sweeps (Lemma 2.3 of the paper).

This file states the main results. The `Challenge` library imports only Mathlib. The definitions are in
`Challenge/Model.lean`, `Challenge/Defs.lean`, `Challenge/Sweep.lean`, `Challenge/DExp.lean` and
`Challenge/KSetsGeom.lean`, with the same text, in the same order, as in `Halving/OAI/Model.lean`,
`Halving/Defs.lean`, `Halving/Sweep.lean`, `Halving/Core/DExp.lean` and `Halving/KSetsGeom.lean`.

* `Halving.dExp_eq_one`: the critical exponent is one (Theorem 2.2).
* `Halving.h_lower`: `n / 2 ≤ h n` for even `n`.
* `Halving.h_upper`: for every `δ > 0`, `h n ≤ n ^ (1 + δ)` for all large `n`.
* `Halving.h_exponent`: `log h(2k) / log(2k) → 1`.
* `Halving.switch_near_linear`, `Halving.halving_near_linear`: for every `δ > 0`, the number of
  rank-`k` switches of a generic `n`-point set and the number of halving lines of an `n`-point set in
  general position (`n` even) are `O(n^{1+δ})`, for the statistics `switchCount` and `halvingCount` of
  OpenAI's halving-lines statement.
* `Halving.kSets_kEdges_upper`: for every `ε > 0` there is `C` such that every set of `n` points with no
  three collinear has at most `C n^{1+ε}` `k`-sets for every `1 ≤ k < n` and at most `C n^{1+ε}`
  `k`-edges for every `k`.
-/

namespace Halving

/-- The proof of Theorem 2.2 (§§2.1–6): the critical exponent is one. -/
theorem dExp_eq_one : dExp = 1 := by
  sorry

/-- Points on the parabola `t ↦ (t, t^2)`, `t = 0, …, n-1`, have no three collinear and, for
even `n`, at least `n / 2` halving lines. -/
theorem h_lower (n : ℕ) (hn : Even n) : n / 2 ≤ h n := by
  sorry

section Main

open Filter Topology

/-- Upper bound: for every `δ > 0`, `h n ≤ n ^ (1 + δ)` for all large `n`. -/
theorem h_upper (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (h n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
  sorry

/-- `h(n) = n^{1+o(1)}` along even `n`. -/
theorem h_exponent :
    Tendsto (fun k : ℕ => Real.log (h (2 * k)) / Real.log (2 * k)) atTop (𝓝 1) := by
  sorry

end Main

section OAIStatement

open OAI.PlanarHalving

/-- **All ranks.**  For every `δ > 0`: `switchCount P k ≤ C n^{1+δ}` for generic `P` and all `k`. -/
theorem switch_near_linear (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ P : Fin n → Point, Generic P →
      ∀ k : ℕ, k ≤ n → (switchCount P k : ℝ) ≤ C * (n : ℝ) ^ (1 + δ) := by
  sorry

/-- **Halving lines.**  For every `δ > 0`: `halvingCount P ≤ C n^{1+δ}` for `n` points in general
position, `n` even. -/
theorem halving_near_linear (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, Even n → n₀ ≤ n → ∀ P : Fin n → Point,
      GeneralPosition P → (halvingCount P : ℝ) ≤ C * (n : ℝ) ^ (1 + δ) := by
  sorry

end OAIStatement

section KSets

open Finset

/-- For every `ε > 0` there is a constant `C` such that every set of `n` points in the plane with
no three collinear has at most `C n^{1+ε}` `k`-sets for every `1 ≤ k < n`, and at most
`C n^{1+ε}` `k`-edges for every `k`. -/
theorem kSets_kEdges_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S →
      (∀ k : ℕ, 1 ≤ k → k < S.card → ((kSets S k).card : ℝ) ≤ C * (S.card : ℝ) ^ (1 + ε)) ∧
      ∀ k : ℕ, ((kEdges S k).card : ℝ) ≤ C * (S.card : ℝ) ^ (1 + ε) := by
  sorry

end KSets

end Halving
