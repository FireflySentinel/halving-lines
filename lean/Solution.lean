module

public import Halving.Main
public import Halving.OAIStatement
public import Halving.KSets

/-!
# The theorems stated in `Challenge.lean`

The declarations listed in `comparator.json` have the names and types of `Challenge.lean` and are proved
in the modules imported here.

* `Halving.dExp_eq_one`: `Halving/Core.lean`.
* `Halving.h_lower`: `Halving/Lower.lean`.
* `Halving.h_upper`, `Halving.h_exponent`: `Halving/Main.lean`.
* `Halving.switch_near_linear`, `Halving.halving_near_linear`: `Halving/OAIStatement.lean`.
* `Halving.kSets_kEdges_upper`: `Halving/KSets.lean`.

The definitions of `Challenge.lean` are in `Halving/OAI/Model.lean`, `Halving/Defs.lean`,
`Halving/Sweep.lean`, `Halving/Core/DExp.lean` and `Halving/KSetsGeom.lean`.
-/
