module

public import HalvingDefinitions

@[expose] public section

namespace Halving.Flags

open Finset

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
