module

public import HalvingDefinitions

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace Halving

namespace Sweep

variable {ι : Type*} [Fintype ι] (C : Sweep ι)

def Active (k : ℕ) (u v : ℝ) (i : ι) : Prop :=
  ∃ s t, u ≤ s ∧ s ≤ v ∧ u ≤ t ∧ t ≤ v ∧ C.Generic s ∧ C.Generic t ∧
    i ∈ C.marked k s ∧ i ∉ C.marked k t

def activity (k : ℕ) (u v : ℝ) : ℕ :=
  (univ.filter fun i => C.Active k u v i).card

end Sweep

structure Intervals {ι : Type*} [Fintype ι] (C : Sweep ι) (m : ℕ) where
  u : Fin m → ℝ
  v : Fin m → ℝ
  gen_u : ∀ i, C.Generic (u i)
  gen_v : ∀ i, C.Generic (v i)
  lt : ∀ i, u i < v i
  disj : ∀ i j, i < j → v i ≤ u j

def AValues (m : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m), 0 < N ∧
      ∀ t, a * N ≤ C.activity k (I.u t) (I.v t)}

def A (m : ℕ) : ℝ := sSup (AValues m)

structure SIntervals (n l : ℕ) where
  t₀ : Fin l → Fin n
  t₁ : Fin l → Fin n
  le : ∀ j, t₀ j ≤ t₁ j
  disj : ∀ j j', j < j' → t₁ j ≤ t₀ j'

def DValues (m : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m), 0 < N ∧
      ∀ t, a * N ≤ ((C.marked k (I.u t)) \ (C.marked k (I.v t))).card}

def Dfun (m : ℕ) : ℝ := sSup (DValues m)

def dExp : ℝ :=
  sSup ((fun l : ℕ => -Real.log (A l) / Real.log l) '' {l | 2 ≤ l})

namespace TSys

variable {n : ℕ}

def Inside {l : ℕ} (I : SIntervals n l) (t₀ t₁ : Fin n) : Prop := ∀ j, t₀ ≤ I.t₀ j ∧ I.t₁ j ≤ t₁

end TSys

end Halving
