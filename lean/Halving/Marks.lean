module

public import Halving.Marks.Lemma5_2
public import Halving.Marks.Lemma5_5
public import Halving.Core.Lemma4_1

@[expose] public section

namespace Halving.Marks

theorem hyp_lemma4_1 : Lemma5_5.Hyp_lemma4_1 := fun hξ b₁ => lemma4_1_sparse hξ b₁

theorem lemma5_5 (p : ℝ) (hp : 1 < p) (h4 : Lemma5_5.Hyp_eq2_1 p) (h5 : Lemma5_5.Hyp_lemma5_4 p) :
    type_of% (Lemma5_5.lemma5_5_bridge p hp h4 h5 hyp_lemma4_1) :=
  Lemma5_5.lemma5_5_bridge p hp h4 h5 hyp_lemma4_1

end Halving.Marks
