module

public import Mathlib

/-!
# Halving lines: the statement

A finite planar point set `S` with no three collinear points, `|S| = n` even.
A *halving line* is a line through two points of `S` with exactly `(n-2)/2` points
of `S` strictly on each side.  `h n` is the maximum number of halving lines.
-/

@[expose] public section

namespace Halving

/-- Points of the plane. -/
abbrev Pt := ℝ × ℝ

/-- Twice the signed area of the triangle `p q r`. -/
def orient (p q r : Pt) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- No three distinct points of `S` are collinear. -/
def NoThreeCollinear (S : Finset Pt) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0

/-- The line through `p` and `q` halves `S`: each open side contains
`(|S| - 2) / 2` points of `S`. -/
def IsHalving (S : Finset Pt) (p q : Pt) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
    2 * (S.filter fun r => 0 < orient p q r).card + 2 = S.card ∧
    2 * (S.filter fun r => orient p q r < 0).card + 2 = S.card

open Classical in
/-- The halving lines of `S`, each recorded as the two-point subset of `S` it passes through. -/
noncomputable def halvingLines (S : Finset Pt) : Finset (Finset Pt) :=
  (S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsHalving S p q

/-- `h n`: the maximum number of halving lines of an `n`-point set with no three collinear. -/
noncomputable def h (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset Pt, S.card = n ∧ NoThreeCollinear S ∧ (halvingLines S).card = k}

end Halving
