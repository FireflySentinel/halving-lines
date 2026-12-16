module

public import Halving.Thm2_2.Choice
public import Halving.Thm2_2.Depth
public import Halving.Thm2_2.Segments
public import Halving.Thm2_2.Family

/-!
# Proof of Theorem 2.2: the contradiction

The lower bound `ℋ ≥ β g₀ W_*/2` (`Packing.thm2_2_lower` with
Lemma 5.3 = `Lemma5_3.hL53` and (6.8) = `Lemma6_3.h_eq6_8_family'`) against the upper bound
`ℋ ≤ ζ W_*` of Proposition 6.2 (`Prop6_2.prop6_2_final`) for `ζ < β g₀/2` (`Thm2_2.contra_inst`), with
the parameters chosen in the order of the proof of Theorem 2.2 (`Thm2_2.dExp_eq_one_of`).

`dExp_eq_one_of_hgood`: `dExp = 1` under the explicit hypothesis `HGood` of `Halving.Thm2_2.Hyp`: the
good position after a selected segment (`Lemma6_3.HypGoodPos`) on the inputs `TreeInput.treeInput`.
-/

@[expose] public section

namespace Halving
namespace Thm2_2

/-- The tree models (`SlopeTree.treeModels_exist`), with `GeomHyp` from `geomHyp_holds`. -/
theorem treeModels_holds : TreeModelsStmt := fun hd => by
  obtain ⟨CA, CI, CL, hCL, hG⟩ := geomHyp_holds
  exact SlopeTree.treeModels_exist hd hCL hG

/-- **Theorem 2.2 (`d = 1`)** under the explicit hypothesis `HGood`. -/
theorem dExp_eq_one_of_hgood (hgood : HGood) : dExp = 1 :=
  dExp_eq_one_of hgood treeModels_holds depth_holds nextSeg_holds rpos_holds paths_holds l55_holds
    near_holds ev_holds

end Thm2_2
end Halving
