module

public import Mathlib

@[expose] public section

namespace OAI

namespace PlanarHalving

abbrev Point := ℝ × ℝ

def orient (p q r : Point) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def GeneralPosition {n : ℕ} (P : Fin n → Point) : Prop :=
  Function.Injective P ∧ ∀ i j l, i ≠ j → j ≠ l → i ≠ l →
    orient (P i) (P j) (P l) ≠ 0

noncomputable def sideCount {n : ℕ} (P : Fin n → Point) (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun l => 0 < orient (P i) (P j) (P l)).card

noncomputable def halvingCount {n : ℕ} (P : Fin n → Point) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ sideCount P ij.1 ij.2 = (n - 2) / 2 ∧
      sideCount P ij.2 ij.1 = (n - 2) / 2).card

noncomputable def slope (p q : Point) : ℝ := (q.2 - p.2) / (q.1 - p.1)

def Generic {n : ℕ} (P : Fin n → Point) : Prop :=
  GeneralPosition P ∧
  (∀ i j, i ≠ j → (P i).1 ≠ (P j).1) ∧
  (∀ i j a b, i < j → a < b → slope (P i) (P j) = slope (P a) (P b) →
    i = a ∧ j = b) ∧
  (∀ i j a b c d, i < j → a < b → c < d →
    (i, j) ≠ (a, b) → (c, d) ≠ (i, j) → (c, d) ≠ (a, b) →
    ∀ z : Point, z ∈ openSegment ℝ (P i) (P j) →
      z ∈ openSegment ℝ (P a) (P b) → z ∉ segment ℝ (P c) (P d))

noncomputable def belowCount {n : ℕ} (P : Fin n → Point) (i j : Fin n) : ℕ :=
  let s := slope (P i) (P j)
  (Finset.univ.filter fun l => (P l).2 - s * (P l).1 <
    (P i).2 - s * (P i).1).card
noncomputable def switchCount {n : ℕ} (P : Fin n → Point) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ 0 < k ∧ k < n ∧ belowCount P ij.1 ij.2 = k - 1).card
end PlanarHalving

end OAI

namespace Halving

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

end Halving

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

noncomputable def dExp : ℝ :=
  sSup ((fun l : ℕ => -Real.log (A l) / Real.log l) '' {l | 2 ≤ l})

end Halving

namespace Halving

open Finset

def IsKEdge (S : Finset Pt) (k : ℕ) (p q : Pt) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
    ((S.filter fun r => 0 < orient p q r).card = k ∨ (S.filter fun r => orient p q r < 0).card = k)
open Classical in
noncomputable def kEdges (S : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  (S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsKEdge S k p q

def IsKSet (S : Finset Pt) (k : ℕ) (T : Finset Pt) : Prop :=
  T ⊆ S ∧ T.card = k ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    (∀ p ∈ T, a * p.1 + b * p.2 < c) ∧ ∀ p ∈ S, p ∉ T → c < a * p.1 + b * p.2

open Classical in
noncomputable def kSets (S : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  (S.powersetCard k).filter fun T => IsKSet S k T

end Halving

namespace Halving
theorem dExp_eq_one : dExp = 1 := by
  sorry

theorem h_lower (n : ℕ) (hn : Even n) : n / 2 ≤ h n := by
  sorry

section Main

open Filter Topology

theorem h_upper (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (h n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
  sorry

theorem h_exponent :
    Tendsto (fun k : ℕ => Real.log (h (2 * k)) / Real.log (2 * k)) atTop (𝓝 1) := by
  sorry
end Main

section OAIStatement

open OAI.PlanarHalving

theorem switch_near_linear (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ P : Fin n → Point, Generic P →
      ∀ k : ℕ, k ≤ n → (switchCount P k : ℝ) ≤ C * (n : ℝ) ^ (1 + δ) := by
  sorry

theorem halving_near_linear (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, Even n → n₀ ≤ n → ∀ P : Fin n → Point,
      GeneralPosition P → (halvingCount P : ℝ) ≤ C * (n : ℝ) ^ (1 + δ) := by
  sorry
end OAIStatement

section KSets

open Finset
theorem kSets_kEdges_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S →
      (∀ k : ℕ, 1 ≤ k → k < S.card → ((kSets S k).card : ℝ) ≤ C * (S.card : ℝ) ^ (1 + ε)) ∧
      ∀ k : ℕ, ((kEdges S k).card : ℝ) ≤ C * (S.card : ℝ) ^ (1 + ε) := by
  sorry

end KSets

end Halving
