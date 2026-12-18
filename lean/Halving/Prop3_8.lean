module

public import Halving.Prop3_8.Choice
public import Halving.Prop3_8.Depth
public import Halving.Prop3_8.Segments
public import Halving.Prop3_8.Family

@[expose] public section

namespace Halving
namespace Prop3_8

theorem treeModels_holds : TreeModelsStmt := fun hd => by
  obtain ⟨CA, CI, CL, hCL, hG⟩ := geomHyp_holds
  exact SlopeTree.treeModels_exist hd hCL hG

theorem dExp_eq_one_of_hgood (hgood : HGood) : dExp = 1 :=
  dExp_eq_one_of hgood treeModels_holds depth_holds nextSeg_holds rpos_holds paths_holds l62_holds
    near_holds ev_holds

end Prop3_8
end Halving
