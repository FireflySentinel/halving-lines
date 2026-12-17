module

public import Halving.Forks.Tree

/-!
# §4.2: binned sums and value drops

Sums over finite sets bounded through counts in unit bins, and the logarithmic drop of a node
value.
-/

@[expose] public section

namespace Halving.Forks

open Finset Real

/-- Sorting a finite sum into unit bins of a nonnegative parameter u. -/
theorem sum_le_bins {α : Type*} (S : Finset α) (u : α → ℝ) (g : α → ℝ) (W B : ℕ → ℝ)
    (lo hi : ℕ) (hrange : ∀ E ∈ S, lo ≤ ⌊u E⌋₊ ∧ ⌊u E⌋₊ < hi)
    (hg : ∀ E ∈ S, g E ≤ W ⌊u E⌋₊) (hW : ∀ j, 0 ≤ W j)
    (hB : ∀ j ∈ Finset.Ico lo hi, ((S.filter (fun E => ⌊u E⌋₊ = j)).card : ℝ) ≤ B j) :
    ∑ E ∈ S, g E ≤ ∑ j ∈ Finset.Ico lo hi, B j * W j := by
  classical
  calc ∑ E ∈ S, g E ≤ ∑ E ∈ S, W ⌊u E⌋₊ := Finset.sum_le_sum hg
    _ = ∑ j ∈ Finset.Ico lo hi, ∑ E ∈ S.filter (fun E => ⌊u E⌋₊ = j), W ⌊u E⌋₊ := by
        rw [Finset.sum_fiberwise_of_maps_to]
        intro E hE
        rw [Finset.mem_Ico]
        exact hrange E hE
    _ = ∑ j ∈ Finset.Ico lo hi, ((S.filter (fun E => ⌊u E⌋₊ = j)).card : ℝ) * W j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_congr rfl (fun E hE => by rw [(Finset.mem_filter.mp hE).2]),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.Ico lo hi, B j * W j := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (hB j hj) (hW j)

/-- Value drop between a segment start V and a cell E. -/
noncomputable def vdrop {ι : Type*} (s : Finset ι → ℝ) (V E : Finset ι) : ℝ := Real.log (s V / s E)

end Halving.Forks
