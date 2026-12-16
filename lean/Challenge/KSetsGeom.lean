import Challenge.Defs

/-!
# `k`-edges and `k`-sets

The definitions have the same text, in the same order, as the first four definitions of
`Halving/KSetsGeom.lean`.
-/

namespace Halving

open Finset

/-- The line through `p` and `q` is a `k`-edge of `S`: one of its open sides contains exactly
`k` points of `S`. -/
def IsKEdge (S : Finset Pt) (k : ℕ) (p q : Pt) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
    ((S.filter fun r => 0 < orient p q r).card = k ∨ (S.filter fun r => orient p q r < 0).card = k)

open Classical in
/-- The `k`-edges of `S`, each recorded as the two-point subset of `S` it passes through. -/
noncomputable def kEdges (S : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  (S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsKEdge S k p q

/-- `T` is a `k`-set of `S`: a `k`-element subset of `S` that a line strictly separates from the
rest of `S`. -/
def IsKSet (S : Finset Pt) (k : ℕ) (T : Finset Pt) : Prop :=
  T ⊆ S ∧ T.card = k ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    (∀ p ∈ T, a * p.1 + b * p.2 < c) ∧ ∀ p ∈ S, p ∉ T → c < a * p.1 + b * p.2

open Classical in
/-- The `k`-sets of `S`. -/
noncomputable def kSets (S : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  (S.powersetCard k).filter fun T => IsKSet S k T

end Halving
