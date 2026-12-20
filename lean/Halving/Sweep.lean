module

public import Mathlib

@[expose] public section

namespace Halving

open Finset

structure Sweep (ι : Type*) where
  x : ι → ℝ
  y : ι → ℝ
  hx : Function.Injective x

namespace Sweep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Sweep ι)

def val (i : ι) (s : ℝ) : ℝ := s * C.x i - C.y i

def Generic (s : ℝ) : Prop := Function.Injective fun i => C.val i s

open Classical in
noncomputable def marked (k : ℕ) (s : ℝ) : Finset ι :=
  univ.filter fun i => (univ.filter fun j => C.val i s < C.val j s).card < k
def Active (k : ℕ) (u v : ℝ) (i : ι) : Prop :=
  ∃ s t, u ≤ s ∧ s ≤ v ∧ u ≤ t ∧ t ≤ v ∧ C.Generic s ∧ C.Generic t ∧
    i ∈ C.marked k s ∧ i ∉ C.marked k t

open Classical in
noncomputable def activity (k : ℕ) (u v : ℝ) : ℕ :=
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

noncomputable def A (m : ℕ) : ℝ := sSup (AValues m)

end Halving
