module

public import Halving.SlopeTree
public import Halving.SlopeTree.Lemma4_1Windows

/-!
# `SlopeTree.GeomHyp` from (2.1) and Lemma 4.1

The inputs `ActData`, `Lemma4_1Win`, `Lemma4_1Int` of `Forks.lemma4_2_geom`, `cor4_3_geom` for the configuration
of a setup (`Halving/SlopeTree/Activity`, `Halving/SlopeTree/Lemma4_1Windows`): the activity of slope intervals with (2.1) from
`sum_act_rpow_le` (via `prop_eq2_1_dExp`), Lemma 4.1 (`lemma4_1_sparse`, `Halving/SlopeTree/Lemma4_1Sweep`) for the window
end states on the active points of an interval, and the neighbour-rank comparison
(`dist_of_manyIn`, `negSweep`) followed by Lemma 4.1 for disjoint subintervals.
Constants: `CA = CA_eq2_1`, `CI = CI_lemma4_1`, `CL = CL_lemma4_1`.
-/

@[expose] public section

namespace Halving

open SlopeTree SlopeTreeGeom

theorem geomHyp_holds : ∃ (CA : ℝ → ℝ) (CI CL : ℝ → ℕ → ℝ),
    (∀ ξ b1, 0 ≤ CL ξ b1) ∧ GeomHyp (1 / dExp) CA CI CL := by
  refine ⟨CA_eq2_1, CI_lemma4_1, CL_lemma4_1, CL_lemma4_1_nonneg, ?_⟩
  intro N F hm θ hθ _ _ _
  obtain ⟨y', hy1, hy2⟩ := exists_perturb F
  refine ⟨actData F hm θ hθ, ?_, ?_⟩
  · intro ξ hξ b1 α β s₀ W hW hB
    exact lemma4_1win F hy1 hy2 hξ b1 α β s₀ W hW hB
  · intro ξ hξ b1 α β s₀ τ' K J hτ hJ hd hb
    exact lemma4_1int F hy1 hy2 hξ b1 α β s₀ τ' K J hτ hJ hd hb

end Halving
