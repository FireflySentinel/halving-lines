module

public import Halving.Process.TreeInput
public import Halving.Prop6_2.Averages

/-!
# The input of the process from a tree model, §6.3: `HorizInfo.Link` on the input `treeInput`

For every process `π` on the input `TreeInput.treeInput M σ` of a tree model `M`: the link `HorizInfo.Link`
with the flag tree `M.T` (root `M.θ`, depth and key of a cell `Prod.fst`, `Prod.snd`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Classical

namespace Halving
namespace TreeInput

open Finset Process SlopeTree Segments

variable {M : TreeModel} {σ : SegPar}

/-- **`HorizInfo.Link`** for every process on the input. -/
theorem link_A (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) :
    HorizInfo.Link π M.T M.θ Prod.fst Prod.snd := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  exact
    { μ_eq := fun g => rfl
      key_eq := fun i g => M.key_floor i g
      sc_eq := fun c => rfl
      wc_eq := fun c => rfl
      dep_le := fun l g => by
        show (cellA M σ l (M.F.flagSlope g.1)).1 ≤ (cellA M σ (l + 1) (M.F.flagSlope g.1)).1
        rw [cellA_flag, cellA_flag]
        exact dpt_mono l g }

end TreeInput
end Halving
