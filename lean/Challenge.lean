module

public import Mathlib

/-!
# Planar `k`-sets and halving lines: the exponent is one

Let `S` be a finite set of points in the plane with no three collinear. A *halving line* of `S` passes
through two points of `S` and has `(|S| - 2) / 2` points of `S` strictly on each side; `Halving.h n` is
the maximum number of halving lines of an `n`-point set. A *`k`-set* of `S` is a `k`-element subset that
a line strictly separates from the rest of `S`, and a *`k`-edge* is a line through two points of `S` with
exactly `k` points of `S` on one open side.

Erdős, Lovász, Simmons and Straus conjectured in 1973 that `h(n) = o(n^{1+ε})` for every `ε > 0`. The
statements below give `n / 2 ≤ h(n) ≤ n^{1+δ}` for even `n`, the upper bound for every `δ > 0` and all
large `n`, so `h(n) = n^{1+o(1)}` and the conjecture holds. The same bound `O_ε(n^{1+ε})` is proved for
the number of `k`-sets and of `k`-edges, uniformly in `k`.

The proof goes through rotating sweeps. A slope `s` orders the points of a configuration by
`s * x - y`, and the first `k` points are marked. A point is active in an interval of slopes if its mark
changes there. `Halving.A m` is the supremum of the numbers `a` for which some configuration of `N` points,
some rank and some `m` disjoint intervals of slopes all have at least `a * N` active points, and
`Halving.dExp` is the exponent `d` in `A(m) = m^{-d+o(1)}`.

## Statements

* `Halving.dExp_eq_one`: `d = 1`, that is, `A(m) = m^{-1+o(1)}` (Theorem 2.2 of the paper).
* `Halving.h_lower`: `n / 2 ≤ h n` for even `n`.
* `Halving.h_upper`: for every `δ > 0`, `h n ≤ n ^ (1 + δ)` for all large `n` (Theorem 1.2, upper bound).
* `Halving.h_exponent`: `log h(2k) / log(2k) → 1` (Theorem 1.2, the limit).
* `Halving.switch_near_linear`: for every `δ > 0`, the number `switchCount P k` of rank-`k` switches of a
  generic `n`-point set is at most `C n^{1+δ}`, with `C` depending only on `δ`.
* `Halving.halving_near_linear`: for every `δ > 0`, the number `halvingCount P` of halving lines of `n`
  points in general position, `n` even and large, is at most `C n^{1+δ}`, with `C` depending only on `δ`.
* `Halving.kSets_kEdges_upper`: for every `ε > 0` there is `C` such that every set of `n` points with no
  three collinear has at most `C n^{1+ε}` `k`-sets for every `1 ≤ k < n` and at most `C n^{1+ε}`
  `k`-edges for every `k`. Theorem 1.3 of the paper has `n min(k, n-k)^ε` and `n min(k+1, n-1-k)^ε` on
  the right-hand sides.

The definitions in the namespace `OAI.PlanarHalving` are those of `lean/OAI/Combinatorics/HalvingLines/Model.lean`
in https://github.com/openai/math (Apache License 2.0); `halvingCount` and `switchCount` are the statistics
of the point-set statement there.
-/

@[expose] public section

/-! ## Point sets indexed by `Fin n` -/

namespace OAI

namespace PlanarHalving

/-- Points of the plane. -/
abbrev Point := ℝ × ℝ

/-- Twice the signed area of the triangle `p q r`: positive if `r` lies to the left of the line
directed from `p` to `q`, negative if it lies to the right, zero if the three points are collinear. -/
def orient (p q r : Point) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- The points `P 0, …, P (n-1)` are distinct and no three of them are collinear. -/
def GeneralPosition {n : ℕ} (P : Fin n → Point) : Prop :=
  Function.Injective P ∧ ∀ i j l, i ≠ j → j ≠ l → i ≠ l →
    orient (P i) (P j) (P l) ≠ 0

/-- The number of points strictly to the left of the line directed from `P i` to `P j`. -/
noncomputable def sideCount {n : ℕ} (P : Fin n → Point) (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun l => 0 < orient (P i) (P j) (P l)).card

/-- The number of halving lines: pairs `i < j` such that the line through `P i` and `P j` has
`(n - 2) / 2` points strictly on each side. -/
noncomputable def halvingCount {n : ℕ} (P : Fin n → Point) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ sideCount P ij.1 ij.2 = (n - 2) / 2 ∧
      sideCount P ij.2 ij.1 = (n - 2) / 2).card

/-- The slope of the line through `p` and `q`, for points with different abscissae. -/
noncomputable def slope (p q : Point) : ℝ := (q.2 - p.2) / (q.1 - p.1)

/-- Generic point sets: general position, distinct abscissae, distinct slopes for distinct pairs of
points, and no point common to three of the segments joining pairs of points, where the first two
segments are taken without their endpoints. -/
def Generic {n : ℕ} (P : Fin n → Point) : Prop :=
  GeneralPosition P ∧
  (∀ i j, i ≠ j → (P i).1 ≠ (P j).1) ∧
  (∀ i j a b, i < j → a < b → slope (P i) (P j) = slope (P a) (P b) →
    i = a ∧ j = b) ∧
  (∀ i j a b c d, i < j → a < b → c < d →
    (i, j) ≠ (a, b) → (c, d) ≠ (i, j) → (c, d) ≠ (a, b) →
    ∀ z : Point, z ∈ openSegment ℝ (P i) (P j) →
      z ∈ openSegment ℝ (P a) (P b) → z ∉ segment ℝ (P c) (P d))

/-- The number of points strictly below the line through `P i` and `P j`. -/
noncomputable def belowCount {n : ℕ} (P : Fin n → Point) (i j : Fin n) : ℕ :=
  let s := slope (P i) (P j)
  (Finset.univ.filter fun l => (P l).2 - s * (P l).1 <
    (P i).2 - s * (P i).1).card

/-- The number of rank-`k` switches: pairs `i < j` such that exactly `k - 1` points lie strictly below
the line through `P i` and `P j`, for `0 < k < n` (and `0` for other `k`). For a generic `P` these
are the changes, as `s` runs through `ℝ`, of the set of the `k` points with the smallest `y - s * x`. -/
noncomputable def switchCount {n : ℕ} (P : Fin n → Point) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ 0 < k ∧ k < n ∧ belowCount P ij.1 ij.2 = k - 1).card

end PlanarHalving

end OAI

/-! ## Halving lines and `h n` -/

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

/-! ## Rotating sweeps and the activity function `A` -/

namespace Halving

open Finset

/-- A finite family of points with distinct `x`-coordinates. -/
structure Sweep (ι : Type*) where
  x : ι → ℝ
  y : ι → ℝ
  hx : Function.Injective x

namespace Sweep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Sweep ι)

/-- The value of the point `i` at slope `s`. -/
def val (i : ι) (s : ℝ) : ℝ := s * C.x i - C.y i

/-- A slope is generic when all values are distinct. -/
def Generic (s : ℝ) : Prop := Function.Injective fun i => C.val i s

open Classical in
/-- The rank-`k` marked set at slope `s`: points with fewer than `k` points strictly above. -/
noncomputable def marked (k : ℕ) (s : ℝ) : Finset ι :=
  univ.filter fun i => (univ.filter fun j => C.val i s < C.val j s).card < k

/-- `i` changes its marking at some generic slopes inside `[u, v]`. -/
def Active (k : ℕ) (u v : ℝ) (i : ι) : Prop :=
  ∃ s t, u ≤ s ∧ s ≤ v ∧ u ≤ t ∧ t ≤ v ∧ C.Generic s ∧ C.Generic t ∧
    i ∈ C.marked k s ∧ i ∉ C.marked k t

open Classical in
/-- Number of active points of the slope interval `[u, v]`. -/
noncomputable def activity (k : ℕ) (u v : ℝ) : ℕ :=
  (univ.filter fun i => C.Active k u v i).card

end Sweep

/-- `m` pairwise disjoint slope intervals with generic endpoints. -/
structure Intervals {ι : Type*} [Fintype ι] (C : Sweep ι) (m : ℕ) where
  u : Fin m → ℝ
  v : Fin m → ℝ
  gen_u : ∀ i, C.Generic (u i)
  gen_v : ∀ i, C.Generic (v i)
  lt : ∀ i, u i < v i
  disj : ∀ i j, i < j → v i ≤ u j

/-- The values `a` such that some configuration of `N > 0` points, some rank and some `m`
disjoint intervals all have activity at least `a * N`. -/
def AValues (m : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m), 0 < N ∧
      ∀ t, a * N ≤ C.activity k (I.u t) (I.v t)}

/-- The minimal-activity function `A(m)`. -/
noncomputable def A (m : ℕ) : ℝ := sSup (AValues m)

/-- `d = sup_{l ≥ 2} -log A(l) / log l` (Lemma 2.3). -/
noncomputable def dExp : ℝ :=
  sSup ((fun l : ℕ => -Real.log (A l) / Real.log l) '' {l | 2 ≤ l})

end Halving

/-! ## `k`-edges and `k`-sets -/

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

/-! ## The results -/

namespace Halving

/-- Theorem 2.2: the critical exponent is one, that is, `A(m) = m^{-1+o(1)}`. -/
theorem dExp_eq_one : dExp = 1 := by
  sorry

/-- Lower bound: for even `n` there is a set of `n` points with no three collinear and at least
`n / 2` halving lines. -/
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
