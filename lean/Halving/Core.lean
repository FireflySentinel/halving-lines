import Halving.Sweep
import Halving.Core.Critical
import Halving.Prop3_1.CoverAbstract
import Halving.Thm2_2
import Halving.Lemma6_3.ShortSegments
import Halving.Process.TreeInputGood

/-!
# The core: the activity exponent equals one

`dExp_eq_one` is Theorem 2.2: assuming `dExp < 1` ((4.1)), §§2.1–6 of the paper
derive a contradiction (proof of Theorem 2.2).
-/

namespace Halving

/-- The proof of Theorem 2.2 (§§2.1–6): the critical exponent is one. -/
theorem dExp_eq_one : dExp = 1 :=
  Thm2_2.dExp_eq_one_of_hyps TreeInput.hGood_holds Lemma6_3.h_eq6_8_holds

theorem core : ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, 2 ≤ l ∧ A l ≤ (l : ℝ) ^ (-(1 - ε)) :=
  core_of_dExp_eq_one dExp_eq_one

end Halving
