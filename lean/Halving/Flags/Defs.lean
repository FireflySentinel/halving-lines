module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# §2.1, §5: definitions

* A *threshold system*: finitely many lines `s ↦ s * x i - y i`, a sequence of state slopes
  `σ j` with separating values `θ j`; at state `j` the marked set is the set of lines strictly
  above `θ j`.  The activity of a block of consecutive states is the number of points whose
  marking is not constant on it.  `Prop_eq2_1 p` is (2.1) of §2 in this form (an explicit hypothesis,
  to be supplied from §2).
* `StepSys N`: `N` points of mass `1/N`, a fixed-rank sequence of states such that between
  consecutive states there is at most one exchange (one point `out j` leaves, one point `inn j`
  enters) and nothing else happens to the marked set (field `sep`); i.e. the states record all
  exchanges.  The slope of an exchange is the slope at which the values of `out j` and `inn j`
  coincide.
* `FlagSetup N`: a `StepSys` with `m` designated windows (state index pairs `u t < v t`), each of
  one-sided endpoint distance `c` points (`b = c/N`), and a chosen exit exchange for every
  net-lost point of every window.  Flags, their probability, compressed steps, and the local mass
  `r(I,U)` of §5.
-/

@[expose] public section

namespace Halving.Flags

open Finset

section Thr

variable {κ : Type*} [Fintype κ]

open Classical in
/-- The marked set at state `j`. -/
noncomputable def thrSet (x y : κ → ℝ) (σ θ : ℕ → ℝ) (j : ℕ) : Finset κ :=
  univ.filter fun i => θ j < σ j * x i - y i

theorem mem_thrSet {x y : κ → ℝ} {σ θ : ℕ → ℝ} {j : ℕ} {i : κ} :
    i ∈ thrSet x y σ θ j ↔ θ j < σ j * x i - y i := by
  classical
  simp [thrSet]

open Classical in
/-- Activity of the block of states `a, …, b`: number of points whose marking is not constant. -/
noncomputable def blockAct (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a b : ℕ) : ℕ :=
  (univ.filter fun i => ∃ j ∈ Finset.Icc a b, ∃ j' ∈ Finset.Icc a b,
    i ∈ thrSet x y σ θ j ∧ i ∉ thrSet x y σ θ j').card

/-- A threshold system of fixed rank on the states `a, …, b`. -/
structure IsThr (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a b : ℕ) : Prop where
  mono : ∀ j, a ≤ j → j < b → σ j < σ (j + 1)
  noTie : ∀ j, a ≤ j → j ≤ b → ∀ i, σ j * x i - y i ≠ θ j
  rank : ∀ j, a ≤ j → j ≤ b → (thrSet x y σ θ j).card = (thrSet x y σ θ a).card

end Thr

/-- (2.1) of §2, for a parent block of states and pairwise non-overlapping sub-blocks
(sharing endpoints allowed), with activities counted in points. -/
def Prop_eq2_1 (p : ℝ) : Prop :=
  ∀ q : ℝ, p < q → ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : Type) [Fintype κ] (x y : κ → ℝ) (σ θ : ℕ → ℝ)
    (a b : ℕ), Function.Injective x → IsThr x y σ θ a b → ∀ (l : ℕ) (blk : Fin l → ℕ × ℕ),
    (∀ i, a ≤ (blk i).1 ∧ (blk i).1 ≤ (blk i).2 ∧ (blk i).2 ≤ b) →
    (∀ i i', i ≠ i' → (blk i).2 ≤ (blk i').1 ∨ (blk i').2 ≤ (blk i).1) →
    ∑ i, ((blockAct x y σ θ (blk i).1 (blk i).2 : ℕ) : ℝ) ^ q ≤
      C * ((blockAct x y σ θ a b : ℕ) : ℝ) ^ q

/-- A sweep of `N` equal-mass points whose states `0, …, T` record every exchange. -/
structure StepSys (N : ℕ) where
  x : Fin N → ℝ
  y : Fin N → ℝ
  T : ℕ
  σ : ℕ → ℝ
  θ : ℕ → ℝ
  out : ℕ → Fin N
  inn : ℕ → Fin N
  hx : Function.Injective x
  thr : IsThr x y σ θ 0 T
  step : ∀ j < T, thrSet x y σ θ (j + 1) = thrSet x y σ θ j ∨
    (out j ∈ thrSet x y σ θ j ∧ inn j ∉ thrSet x y σ θ j ∧
      thrSet x y σ θ (j + 1) = insert (inn j) ((thrSet x y σ θ j).erase (out j)))
  sep : ∀ j < T, thrSet x y σ θ (j + 1) ≠ thrSet x y σ θ j → ∀ s ∈ Set.Icc (σ j) (σ (j + 1)), ∀ i,
    (i ∈ thrSet x y σ θ j → i ∈ thrSet x y σ θ (j + 1) →
      min (s * x (out j) - y (out j)) (s * x (inn j) - y (inn j)) < s * x i - y i) ∧
    (i ∉ thrSet x y σ θ j → i ∉ thrSet x y σ θ (j + 1) →
      s * x i - y i < max (s * x (out j) - y (out j)) (s * x (inn j) - y (inn j)))

namespace StepSys

variable {N : ℕ} (S : StepSys N)

/-- Marked set at state `j`. -/
noncomputable def M (j : ℕ) : Finset (Fin N) := thrSet S.x S.y S.σ S.θ j

/-- The value `s x_i - y_i` of point `i` at slope `s`. -/
def val (i : Fin N) (s : ℝ) : ℝ := s * S.x i - S.y i

/-- Step `j` carries an exchange. -/
def IsEx (j : ℕ) : Prop := j < S.T ∧ S.M (j + 1) ≠ S.M j

/-- The slope of the exchange of step `j`: the values of `out j` and `inn j` coincide there. -/
noncomputable def exSlope (j : ℕ) : ℝ :=
  (S.y (S.inn j) - S.y (S.out j)) / (S.x (S.inn j) - S.x (S.out j))

open Classical in
/-- The exchanges whose slope lies in `I`. -/
noncomputable def exSteps (I : Set ℝ) : Finset ℕ :=
  (range S.T).filter fun j => S.M (j + 1) ≠ S.M j ∧ S.exSlope j ∈ I

open Classical in
/-- `A_I`: the points taking part in an exchange whose slope lies in `I`. -/
noncomputable def active (I : Set ℝ) : Finset (Fin N) :=
  univ.filter fun i => ∃ j ∈ S.exSteps I, i = S.out j ∨ i = S.inn j

open Classical in
/-- The exchanges in `I` with exactly one end in `U`. -/
noncomputable def crossSteps (I : Set ℝ) (U : Finset (Fin N)) : Finset ℕ :=
  (S.exSteps I).filter fun j => (S.out j ∈ U ↔ S.inn j ∉ U)

/-- `B(I,U)`: mass of the exchanges in `I` with exactly one end in `U`. -/
noncomputable def Bm (I : Set ℝ) (U : Finset (Fin N)) : ℝ := ((S.crossSteps I U).card : ℝ) / N

/-- The compressed step between states `α` and `β`: the net-lost points send to the net-gained
points the product of their masses divided by the one-sided distance; this is its part with
exactly one end in `U`. -/
noncomputable def cross (α β : ℕ) (U : Finset (Fin N)) : ℝ :=
  ((((S.M α \ S.M β) ∩ U).card * ((S.M β \ S.M α) \ U).card +
      ((S.M α \ S.M β) \ U).card * ((S.M β \ S.M α) ∩ U).card : ℕ) : ℝ) /
    ((N : ℝ) * (S.M α \ S.M β).card)

end StepSys

/-- §2.1: a `StepSys` with `m` designated windows of one-sided distance `c` points each, and a
chosen exit exchange for each net-lost point of each window. -/
structure FlagSetup (N : ℕ) extends StepSys N where
  m : ℕ
  u : ℕ → ℕ
  v : ℕ → ℕ
  uv : ∀ t < m, u t < v t
  vu : ∀ t, t + 1 < m → v t ≤ u (t + 1)
  vT : ∀ t < m, v t ≤ T
  c : ℕ
  c_pos : 0 < c
  dist : ∀ t < m, (thrSet x y σ θ (u t) \ thrSet x y σ θ (v t)).card = c
  exit : ℕ → Fin N → ℕ
  exit_spec : ∀ t < m, ∀ P ∈ thrSet x y σ θ (u t) \ thrSet x y σ θ (v t),
    u t ≤ exit t P ∧ exit t P < v t ∧ P ∈ thrSet x y σ θ (exit t P) ∧
      P ∉ thrSet x y σ θ (exit t P + 1)

namespace FlagSetup

variable {N : ℕ} (F : FlagSetup N)

/-- Net-lost set `L_t` of window `t`. -/
noncomputable def L (t : ℕ) : Finset (Fin N) := F.M (F.u t) \ F.M (F.v t)

/-- Net-gained set `G_t` of window `t`. -/
noncomputable def G (t : ℕ) : Finset (Fin N) := F.M (F.v t) \ F.M (F.u t)

/-- The one-sided endpoint distance `b` (a mass). -/
noncomputable def b : ℝ := (F.c : ℝ) / N

/-- The retained states in order: `u 0, v 0, u 1, v 1, …`. -/
def ρ (i : ℕ) : ℕ := if i % 2 = 0 then F.u (i / 2) else F.v (i / 2)

open Classical in
/-- `B'(I,U)`: the part with exactly one end in `U` of the compressed steps lying in `I`. -/
noncomputable def B' (I : Set ℝ) (U : Finset (Fin N)) : ℝ :=
  ∑ i ∈ range (2 * F.m - 1),
    if Set.Icc (F.σ (F.ρ i)) (F.σ (F.ρ (i + 1))) ⊆ I then F.cross (F.ρ i) (F.ρ (i + 1)) U else 0

/-- §5: the local mass `r(I,U) = μ(A_I ∩ U) + B(I,U) + B'(I,U)`. -/
noncomputable def r (I : Set ℝ) (U : Finset (Fin N)) : ℝ :=
  ((F.active I ∩ U).card : ℝ) / N + F.Bm I U + F.B' I U

open Classical in
/-- Flags `(t, P)`: a window `t` and a net-lost point `P ∈ L_t`. -/
noncomputable def flags : Finset (ℕ × Fin N) :=
  (range F.m ×ˢ univ).filter fun f => f.2 ∈ F.L f.1

/-- The slope `S` of a flag: the slope of the chosen exit exchange. -/
noncomputable def flagSlope (f : ℕ × Fin N) : ℝ := F.exSlope (F.exit f.1 f.2)

/-- (2.3): the separating value `a(S) = S x_P - y_P` at the slope of the flag. -/
noncomputable def aS (f : ℕ × Fin N) : ℝ := F.flagSlope f * F.x f.2 - F.y f.2

/-- The flag probability `ℙ` (uniform window, then uniform net-lost point). -/
noncomputable def prob (E : Finset (ℕ × Fin N)) : ℝ := ((E ∩ F.flags).card : ℝ) / (F.m * F.c)

end FlagSetup

end Halving.Flags
