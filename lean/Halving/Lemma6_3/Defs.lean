module

public import Halving.Lemma6_3.SegModel
public import Halving.Process

/-!
# Lemma 6.3: definitions on the process of §6.1

Objects of (6.8) (Lemma 6.3, `lem:heavyleaves`) on the process of
§6.1 (`Process.Proc`), shared by the files `Halving/Lemma6_3*.lean`:

* `Yof π x₀ y₀ g = a(S) - S x₀ + y₀` with `a(S) = S x_P - y_P` (2.4): the quantity of Lemma 5.5
  for the point `(x₀, y₀)` (the centre recorded on `𝒪`), see (6.9);
* `condH π l g`: the conditional law of the flag given the history after `l` segments;
* `HypL55`: Lemma 5.5 on every history cell, in the native form of `eq6_8_seg` ((5.7) ⇒ (5.8)
  multiplied by the probability of the cell, `u₀ ≥ 0` arbitrary);
* `heavyLab`, `farLab`: the record of segment `l+1` is a leaf of information `> CD` (resp. with `P`
  farther than `κ` times the sides from both midlines of the parent);
* `classMass π l g`: the `σ_e`-probability of the class (centre, midline flag) of `g` on `𝒪`,
  i.e. the probability of the history cell after segment `l+1` divided by that of the atom of `σ_e`;
* `HypDisp`: on `𝒪`, for a far class of probability `≥ 2^{-2D}` the hypothesis of Lemma 5.5 holds
  with `u₀ = CD/2` for the next angular step (§6.4).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Lemma6_3

open Finset Process LowerBound

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-- `a(S) - S x₀ + y₀` for the flag `g`, with `a(S) = S x_P - y_P` (2.4). -/
def Yof (π : Proc N Φ C) (x0 y0 : ℝ) (g : Φ) : ℝ :=
  (π.S g * π.x (π.P g) - π.y (π.P g)) - π.S g * x0 + y0

/-- The conditional law of the flag given the history after `l` segments (the history of `g`). -/
def condH (π : Proc N Φ C) (l : ℕ) (g : Φ) : Φ → ℝ :=
  fun g' => if g' ∈ hAt π.model l g then π.model.μ g' / π.model.toFilt.am (3 * l) g else 0

/-- **Lemma 5.5 on the history cells of the process** (native form of the hypothesis `hL5` of
`eq6_8_seg`): for every history cell, every `u₀ ≥ 0`, every point `(x₀, y₀)` and every set `Fs`
of flags satisfying the hypothesis of Lemma 5.5 for `Y = a(S) - S x₀ + y₀` under the conditional
law of the cell, (5.7) for the next end angle cells implies (5.8), multiplied by the probability
of the cell.  Constants: `c₂`, `c₃`, `c₅` of Lemma 5.5. -/
def HypL55 (π : Proc N Φ C) (q c2 c3 c5 α : ℝ) : Prop :=
  ∀ (l : ℕ) (g : Φ) (u0 : ℝ), 0 ≤ u0 → 0 < π.model.μ g → ∀ (x0 y0 : ℝ) (Fs : Finset Φ),
    DispHyp (condH π l g) Fs (Yof π x0 y0) α u0 →
    (∑ g' ∈ hAt π.model l g with (2 : ℝ) ^ (-(c2 * u0)) < π.model.toFilt.cond (3 * l) g',
        π.model.μ g') ≤ α / 4 * π.model.toFilt.am (3 * l) g →
    (1 / q) * (∑ g' ∈ hAt π.model l g, π.model.μ g' * π.model.tl l g')
        + (c3 * u0 - c5) * π.model.toFilt.am (3 * l) g
      ≤ ∑ g' ∈ hAt π.model l g, π.model.μ g' * Real.logb 2 (π.rr (3 * l) g' / π.rr (3 * l + 1) g')

/-- The label is that of a leaf of information `> CD`. -/
def heavyLab : Lab N → Prop
  | .heavy _ _ => True
  | _ => False

/-- The label is that of a leaf of information `> CD` with `P` far from both midlines of the
parent. -/
def farLab : Lab N → Prop
  | .heavy _ f => f = true
  | _ => False

/-- The `σ_e`-probability of the class of `g` on `𝒪` (segment `l+1`): probability of the history
cell after segment `l+1` over the probability of the atom of `σ_e`. -/
def classMass (π : Proc N Φ C) (l : ℕ) (g : Φ) : ℝ :=
  π.model.toFilt.am (3 * (l + 1)) g / ∑ g' ∈ π.atom l g, π.μ g'

/-- **§6.4, the hypothesis of Lemma 5.5 on `𝒪`**: if the leaf of segment `l+1` has information
`> CD`, `P` is far from the midlines of the parent and the class has `σ_e`-probability at least
`2^{-2D}`, then for the history after segment `l+1` some point `(x₀, y₀)` (the recorded centre)
and some set `Fs` satisfy the hypothesis of Lemma 5.5 with `u₀ = CD/2`. -/
def HypDisp (π : Proc N Φ C) (hH : π.Hyp) (α : ℝ) : Prop :=
  ∀ (l : ℕ) (g : Φ), 0 < π.μ g → Proc.Over hH l g → farLab (π.recOf l g).lab →
    (2 : ℝ) ^ (-(2 * π.Dsc l g)) ≤ classMass π l g →
    ∃ (x0 y0 : ℝ) (Fs : Finset Φ),
      DispHyp (condH π (l + 1) g) Fs (Yof π x0 y0) α (π.Cc * π.Dsc l g / 2)

end Lemma6_3
end Halving
