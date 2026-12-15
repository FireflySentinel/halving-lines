import Halving.Thm2_2.Choice
import Halving.Thm2_2.Depth
import Halving.Thm2_2.Segments
import Halving.Thm2_2.Family
import Halving.Thm2_2.TreeModels

/-!
# Proof of Theorem 2.2: the contradiction

The lower bound `ℋ ≥ β (g₀/2) W_*/2` (`Packing.thm2_2_lower` with
Lemma 5.3 = `Lemma5_3.hL53` and (6.8)) against the upper bound `ℋ ≤ ζ W_*` of Proposition 6.2
(`Prop6_2.prop6_2_final`) for `ζ < β (g₀/2)/2` (`Thm2_2.contra_inst`), with the parameters chosen in
the order of the proof of Theorem 2.2 (`Thm2_2.dExp_eq_one_of`).

`dExp_eq_one_of_hyps`: `dExp = 1` under the two explicit hypotheses of `Halving.Thm2_2.Hyp`:
* `HGood`: the good position after a selected segment (`Lemma6_3.HypGoodPos`) on the inputs
  `TreeInput.treeInput`;
* `H_eq6_8`: (6.8) (Lemma 6.3) in the form of `Lemma6_3.h_eq6_8_family'`, with the hypothesis on the short
  segments restricted to the segments that follow a selected segment.
-/

namespace Halving
namespace Thm2_2

/-- The tree models with the bounds of their constants (`treeModels_exist_ext`) and `GeomHyp` from `geomHyp_holds`. -/
theorem treeModels_holds : TreeModelsStmt := fun hd => by
  obtain ⟨CA, CI, CL, hCL, hG⟩ := geomHyp_holds
  exact treeModels_exist_ext hd hCL hG

/-- **Theorem 2.2 (`d = 1`)** under the explicit hypotheses `HGood` and `H_eq6_8`. -/
theorem dExp_eq_one_of_hyps (hgood : HGood) (hEq6_8 : H_eq6_8) : dExp = 1 :=
  dExp_eq_one_of hgood hEq6_8 treeModels_holds depth_holds selCount_holds short_holds rpos_holds
    paths_holds l55_holds near_holds ev_holds

end Thm2_2
end Halving
