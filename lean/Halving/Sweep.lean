module

public import Mathlib

/-!
# Rotating sweeps and the activity exponent

A sweep configuration is a finite family of points with pairwise distinct `x`-coordinates.
For a slope `s` the value of a point `i` is `s * x i - y i`; the rank-`k` marked set at a
generic slope is the set of `k` points of largest value.

`A m` is the supremum, over all configurations (uniform point mass `1/N`), all ranks and all
`m` pairwise disjoint slope intervals with generic endpoints, of the minimal activity of the
intervals.  The activity of an interval is the mass of the points whose marking changes inside it.
-/

@[expose] public section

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

end Halving
