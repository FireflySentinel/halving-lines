module

public import Mathlib
public import HalvingDefinitions

@[expose] public section

namespace Halving

open Filter Topology

theorem h_exponent :
    Tendsto (fun k : ℕ => Real.log (h (2 * k)) / Real.log (2 * k)) atTop (𝓝 1) := by
  sorry

theorem kSets_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S → ∀ k : ℕ, 1 ≤ k → 2 * k ≤ S.card →
      ((kSets S k).card : ℝ) ≤ C * S.card * (k : ℝ) ^ ε := by
  sorry

theorem packing_theorem (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧
    ∀ (N k m : ℕ) (X : Sweep (Fin N)),
      (∀ i j a b : Fin N, i < j → a < b →
        (X.y j - X.y i) / (X.x j - X.x i) =
        (X.y b - X.y a) / (X.x b - X.x a) → i = a ∧ j = b) →
      1 ≤ k → k < N → 1 ≤ m →
      ∀ I : Fin m → Set ℝ, (∀ j, (I j).OrdConnected) →
        (∀ i j, i ≠ j → Disjoint (interior (I i)) (interior (I j))) →
        ∃ j, X.activityOn k (I j) ≤ Cε * (m : ℝ) ^ (-1 + ε) := by
  sorry

end Halving
