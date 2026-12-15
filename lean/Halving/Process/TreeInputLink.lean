import Halving.Process.TreeInput
import Halving.Prop6_2.Averages

/-!
# The input of the process from a tree model, §6.3: `HorizInfo.Link` and `HorizInfo.SegLink` on the input `treeInput`

For every process `π` on the input `TreeInput.treeInput M σ` of a tree model `M`: the link `HorizInfo.Link`
with the flag tree `M.T` (root `M.θ`, depth and key of a cell `Prod.fst`, `Prod.snd`) and the
segment link (stopping level `M.stop`, the segment parameters `σ`).
-/

set_option linter.unusedSectionVars false

noncomputable section

open Classical

namespace Halving
namespace TreeInput

open Finset Process SlopeTree Segments

variable {M : TreeModel} {σ : SegPar}

theorem bU_eq_horizInfo (o K l : ℕ) : HorizInfo.bU o K l = bU o K l := rfl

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

/-- **`HorizInfo.SegLink`** for every process on the input. -/
theorem segLink_A (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) :
    HorizInfo.SegLink π M.T Prod.fst M.stop σ.lam0 σ.lam σ.α σ.γ σ.r0 σ.K σ.Q σ.B σ.g1 σ.e σ.e'
      σ.o := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  exact
    { dep_le := fun l g => by
        show (cellA M σ l (M.F.flagSlope g.1)).1 ≤ M.stop g
        rw [cellA_flag]
        exact dpt_le_stop l g
      dep_iff := fun l g i hi => by
        show (cellA M σ l (M.F.flagSlope g.1)).1 ≤ i ↔ _
        rw [cellA_flag]
        exact dpt_le_iff hi
      sel_iff := fun l g => selA_iff l g }

end TreeInput
end Halving
