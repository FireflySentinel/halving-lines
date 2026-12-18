module

public import Halving.Sweep
public import Halving.Core.DFun
public import Halving.Core.DExp
public import Halving.Core.Power
public import Halving.Core.Lemma2_2
public import Halving.Core.Lemma4_1
public import Halving.Prop3_8
public import Halving.Process.TreeInputGood

@[expose] public section

namespace Halving

theorem dExp_eq_one : dExp = 1 :=
  Prop3_8.dExp_eq_one_of_hgood TreeInput.hGood_holds

theorem core : ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, 2 ≤ l ∧ A l ≤ (l : ℝ) ^ (-(1 - ε)) :=
  core_of_dExp_eq_one dExp_eq_one

end Halving
