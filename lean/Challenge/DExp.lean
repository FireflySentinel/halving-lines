import Challenge.Sweep

/-!
# The critical exponent `d`

The definition has the same text as the first definition of `Halving/Core/DExp.lean`.
-/

namespace Halving

open Finset

/-! ## The critical exponent d -/

/-- `d = sup_{l ≥ 2} -log A(l) / log l` (Lemma 2.3). -/
noncomputable def dExp : ℝ :=
  sSup ((fun l : ℕ => -Real.log (A l) / Real.log l) '' {l | 2 ≤ l})

end Halving
