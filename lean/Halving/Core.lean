module

public import Halving.Sweep
public import Halving.Core.Critical
public import Halving.Thm2_2
public import Halving.Process.TreeInputGood

/-!
# The core: the activity exponent equals one

`dExp_eq_one` is Theorem 2.2: assuming `dExp < 1` ((4.1)), §§2.1–6 of the paper
derive a contradiction (proof of Theorem 2.2).
-/

@[expose] public section

namespace Halving

/-- The proof of Theorem 2.2 (§§2.1–6): the critical exponent is one. -/
theorem dExp_eq_one : dExp = 1 :=
  Thm2_2.dExp_eq_one_of_hgood TreeInput.hGood_holds

theorem core : ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, 2 ≤ l ∧ A l ≤ (l : ℝ) ^ (-(1 - ε)) :=
  core_of_dExp_eq_one dExp_eq_one

end Halving
