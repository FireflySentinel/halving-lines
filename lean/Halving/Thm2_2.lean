module

public import Halving.Thm2_2.Choice
public import Halving.Thm2_2.Depth
public import Halving.Thm2_2.Segments
public import Halving.Thm2_2.Family

@[expose] public section

namespace Halving
namespace Thm2_2

theorem treeModels_holds : TreeModelsStmt := fun hd => by
  obtain ⟨CA, CI, CL, hCL, hG⟩ := geomHyp_holds
  exact SlopeTree.treeModels_exist hd hCL hG

theorem dExp_eq_one_of_hgood (hgood : HGood) : dExp = 1 :=
  dExp_eq_one_of hgood treeModels_holds depth_holds nextSeg_holds rpos_holds paths_holds l55_holds
    near_holds ev_holds

end Thm2_2
end Halving
