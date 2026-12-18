module

public import Halving.Chains.Lemma5_3
public import Halving.Chains.Lemma6_2
public import Halving.Core.Lemma4_1

@[expose] public section

namespace Halving.Chains

theorem hyp_lemma4_1 : Lemma6_2.Hyp_lemma4_1 := fun hξ b₁ => lemma4_1_sparse hξ b₁

theorem lemma6_2 (p : ℝ) (hp : 1 < p) (h4 : Lemma6_2.Hyp_eq2_1 p) (h5 : Lemma6_2.Hyp_lemma2_2 p) :
    type_of% (Lemma6_2.lemma6_2_bridge p hp h4 h5 hyp_lemma4_1) :=
  Lemma6_2.lemma6_2_bridge p hp h4 h5 hyp_lemma4_1

end Halving.Chains
