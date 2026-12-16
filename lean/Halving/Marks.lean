module

public import Halving.Marks.Lemma5_2
public import Halving.Marks.Lemma5_5
public import Halving.Core.Lemma4_1

/-!
# §5.1, §5.2: Lemma 5.2 and Lemma 5.5, with Lemma 4.1

* Lemma 4.1 (sparse sampling) is `Halving.lemma4_1_sparse` (`Halving/Core/Lemma4_1.lean`); it fills
  the hypothesis `Lemma5_5.Hyp_lemma4_1` (`Halving.Marks.hyp_lemma4_1`).
* §5.1, (5.3) and (5.4): `Halving.Marks.Chain.chains_eq5_3`, `chains_eq5_3_pw`, `chains_eq5_4`
  (for `Halving.Flags.FlagSetup` and its local mass `r`).
* §5.2, Lemma 5.5: `Halving.Lemma5_5.lemma5_5_abstract`, `Halving.Lemma5_5.lemma5_5_bridge`, and
  `Halving.Marks.lemma5_5` = the bridge with Lemma 4.1 discharged.
-/

@[expose] public section

namespace Halving.Marks

/-- Lemma 4.1 fills the hypothesis `Lemma5_5.Hyp_lemma4_1`. -/
theorem hyp_lemma4_1 : Lemma5_5.Hyp_lemma4_1 := fun hξ b₁ => lemma4_1_sparse hξ b₁

/-- **Lemma 5.5** for the auxiliary threshold system, with Lemma 4.1 proved; the remaining
hypotheses `Hyp_eq2_1 p`, `Hyp_lemma5_4 p` are (2.1) and Lemma 5.4 (`sum_act_rpow_le`, `lemma5_4_shallow`
with `p = 1/dExp`). -/
theorem lemma5_5 (p : ℝ) (hp : 1 < p) (h4 : Lemma5_5.Hyp_eq2_1 p) (h5 : Lemma5_5.Hyp_lemma5_4 p) :
    type_of% (Lemma5_5.lemma5_5_bridge p hp h4 h5 hyp_lemma4_1) :=
  Lemma5_5.lemma5_5_bridge p hp h4 h5 hyp_lemma4_1

end Halving.Marks
