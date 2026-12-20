module

public import Mathlib

@[expose] public section

namespace Halving

open Finset

abbrev Pt := ℝ × ℝ

def orient (p q r : Pt) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def NoThreeCollinear (S : Finset Pt) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0

def IsHalving (S : Finset Pt) (p q : Pt) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
    2 * (S.filter fun r => 0 < orient p q r).card + 2 = S.card ∧
    2 * (S.filter fun r => orient p q r < 0).card + 2 = S.card

open Classical in
noncomputable def halvingLines (S : Finset Pt) : Finset (Finset Pt) :=
  (S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsHalving S p q

noncomputable def h (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset Pt, S.card = n ∧ NoThreeCollinear S ∧ (halvingLines S).card = k}

def IsKSet (S : Finset Pt) (k : ℕ) (T : Finset Pt) : Prop :=
  T ⊆ S ∧ T.card = k ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    (∀ p ∈ T, a * p.1 + b * p.2 < c) ∧ ∀ p ∈ S, p ∉ T → c < a * p.1 + b * p.2

open Classical in
noncomputable def kSets (S : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  (S.powersetCard k).filter fun T => IsKSet S k T

noncomputable section

structure Sweep (ι : Type*) where
  x : ι → ℝ
  y : ι → ℝ
  hx : Function.Injective x

namespace Sweep

variable {ι : Type*} [Fintype ι] (C : Sweep ι)

def val (i : ι) (s : ℝ) : ℝ := s * C.x i - C.y i

def Generic (s : ℝ) : Prop := Function.Injective fun i => C.val i s

open Classical in
def marked (k : ℕ) (s : ℝ) : Finset ι :=
  univ.filter fun i => (univ.filter fun j => C.val i s < C.val j s).card < k

def ActiveOn (k : ℕ) (I : Set ℝ) (i : ι) : Prop :=
  ∃ s t, s ∈ I ∧ t ∈ I ∧ C.Generic s ∧ C.Generic t ∧
    i ∈ C.marked k s ∧ i ∉ C.marked k t

open Classical in
def activityOn (k : ℕ) (I : Set ℝ) : ℝ :=
  ((univ.filter (C.ActiveOn k I)).card : ℝ) / Fintype.card ι

end Sweep

end

end Halving
