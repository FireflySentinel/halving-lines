module

public import Mathlib

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace Halving.Flags

section

variable {κ : Type*} [Fintype κ]

def thrSet (x y : κ → ℝ) (σ θ : ℕ → ℝ) (j : ℕ) : Finset κ :=
  univ.filter fun i => θ j < σ j * x i - y i

structure IsThr (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a b : ℕ) : Prop where
  mono : ∀ j, a ≤ j → j < b → σ j < σ (j + 1)
  noTie : ∀ j, a ≤ j → j ≤ b → ∀ i, σ j * x i - y i ≠ θ j
  rank : ∀ j, a ≤ j → j ≤ b → (thrSet x y σ θ j).card = (thrSet x y σ θ a).card

end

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

def M (j : ℕ) : Finset (Fin N) := thrSet S.x S.y S.σ S.θ j

def exSlope (j : ℕ) : ℝ :=
  (S.y (S.inn j) - S.y (S.out j)) / (S.x (S.inn j) - S.x (S.out j))

end StepSys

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

def L (t : ℕ) : Finset (Fin N) := F.M (F.u t) \ F.M (F.v t)

def b : ℝ := (F.c : ℝ) / N

def flags : Finset (ℕ × Fin N) :=
  (range F.m ×ˢ univ).filter fun f => f.2 ∈ F.L f.1

def flagSlope (f : ℕ × Fin N) : ℝ := F.exSlope (F.exit f.1 f.2)

end FlagSetup

section

variable {N : ℕ}

def vl (x y : Fin N → ℝ) (i : Fin N) (s : ℝ) : ℝ := s * x i - y i

def topSet (x y : Fin N → ℝ) (k : ℕ) (s : ℝ) : Finset (Fin N) :=
  univ.filter fun i => (univ.filter fun j => vl x y i s < vl x y j s).card < k

def GenAt (x y : Fin N → ℝ) (s : ℝ) : Prop := Function.Injective fun i => vl x y i s

def csl (x y : Fin N → ℝ) (i j : Fin N) : ℝ := (y j - y i) / (x j - x i)

def PairGeneric (x y : Fin N → ℝ) : Prop :=
  ∀ a b a' b', a ≠ b → a' ≠ b' → ¬((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) →
    csl x y a b ≠ csl x y a' b'

def StepSys.FullSweep (F : StepSys N) : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ k < N ∧ ∀ j ≤ F.T,
    GenAt F.x F.y (F.σ j) ∧ F.M j = topSet F.x F.y k (F.σ j)) ∧
  (∀ a b, a ≠ b → ∃ j < F.T, csl F.x F.y a b ∈ Set.Ioo (F.σ j) (F.σ (j + 1))) ∧
  ∀ j < F.T, ∀ a b a' b', a ≠ b → a' ≠ b' →
    csl F.x F.y a b ∈ Set.Ioo (F.σ j) (F.σ (j + 1)) →
    csl F.x F.y a' b' ∈ Set.Ioo (F.σ j) (F.σ (j + 1)) →
      (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')

end

section Thr

variable {κ : Type*} [Fintype κ]

theorem mem_thrSet {x y : κ → ℝ} {σ θ : ℕ → ℝ} {j : ℕ} {i : κ} :
    i ∈ thrSet x y σ θ j ↔ θ j < σ j * x i - y i := by
  classical
  simp [thrSet]

open Classical in
noncomputable def blockAct (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a b : ℕ) : ℕ :=
  (univ.filter fun i => ∃ j ∈ Finset.Icc a b, ∃ j' ∈ Finset.Icc a b,
    i ∈ thrSet x y σ θ j ∧ i ∉ thrSet x y σ θ j').card

end Thr

def Prop_eq2_1 (p : ℝ) : Prop :=
  ∀ q : ℝ, p < q → ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : Type) [Fintype κ] (x y : κ → ℝ) (σ θ : ℕ → ℝ)
    (a b : ℕ), Function.Injective x → IsThr x y σ θ a b → ∀ (l : ℕ) (blk : Fin l → ℕ × ℕ),
    (∀ i, a ≤ (blk i).1 ∧ (blk i).1 ≤ (blk i).2 ∧ (blk i).2 ≤ b) →
    (∀ i i', i ≠ i' → (blk i).2 ≤ (blk i').1 ∨ (blk i').2 ≤ (blk i).1) →
    ∑ i, ((blockAct x y σ θ (blk i).1 (blk i).2 : ℕ) : ℝ) ^ q ≤
      C * ((blockAct x y σ θ a b : ℕ) : ℝ) ^ q

namespace StepSys

variable {N : ℕ} (S : StepSys N)

def val (i : Fin N) (s : ℝ) : ℝ := s * S.x i - S.y i

def IsEx (j : ℕ) : Prop := j < S.T ∧ S.M (j + 1) ≠ S.M j

open Classical in
noncomputable def exSteps (I : Set ℝ) : Finset ℕ :=
  (range S.T).filter fun j => S.M (j + 1) ≠ S.M j ∧ S.exSlope j ∈ I

open Classical in
noncomputable def active (I : Set ℝ) : Finset (Fin N) :=
  univ.filter fun i => ∃ j ∈ S.exSteps I, i = S.out j ∨ i = S.inn j

open Classical in
noncomputable def crossSteps (I : Set ℝ) (U : Finset (Fin N)) : Finset ℕ :=
  (S.exSteps I).filter fun j => (S.out j ∈ U ↔ S.inn j ∉ U)

noncomputable def Bm (I : Set ℝ) (U : Finset (Fin N)) : ℝ := ((S.crossSteps I U).card : ℝ) / N

noncomputable def cross (α β : ℕ) (U : Finset (Fin N)) : ℝ :=
  ((((S.M α \ S.M β) ∩ U).card * ((S.M β \ S.M α) \ U).card +
      ((S.M α \ S.M β) \ U).card * ((S.M β \ S.M α) ∩ U).card : ℕ) : ℝ) /
    ((N : ℝ) * (S.M α \ S.M β).card)

end StepSys

namespace FlagSetup

variable {N : ℕ} (F : FlagSetup N)

noncomputable def G (t : ℕ) : Finset (Fin N) := F.M (F.v t) \ F.M (F.u t)

def ρ (i : ℕ) : ℕ := if i % 2 = 0 then F.u (i / 2) else F.v (i / 2)

open Classical in
noncomputable def B' (I : Set ℝ) (U : Finset (Fin N)) : ℝ :=
  ∑ i ∈ range (2 * F.m - 1),
    if Set.Icc (F.σ (F.ρ i)) (F.σ (F.ρ (i + 1))) ⊆ I then F.cross (F.ρ i) (F.ρ (i + 1)) U else 0

noncomputable def r (I : Set ℝ) (U : Finset (Fin N)) : ℝ :=
  ((F.active I ∩ U).card : ℝ) / N + F.Bm I U + F.B' I U

noncomputable def aS (f : ℕ × Fin N) : ℝ := F.flagSlope f * F.x f.2 - F.y f.2

noncomputable def prob (E : Finset (ℕ × Fin N)) : ℝ := ((E ∩ F.flags).card : ℝ) / (F.m * F.c)

end FlagSetup

end Halving.Flags
