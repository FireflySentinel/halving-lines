import Halving.Segments.Base
import Halving.Segments.Lemma4_4
import Halving.Segments.Units
import Halving.Segments.Maximal
import Halving.Segments.Selection
import Halving.Segments.UnitProps

/-!
# Lemma 4.4, §4.3

Paper: Lemma 4.4 (`lem:good`) is `FlagTree.good_positions` with
`infoP_ge_of_good`, `goodAt_congr`; Proposition 4.5 (`prop:segments`) is `FlagTree.segments_main`
with `exists_offset` and the properties below.  Terminology: the "units" here (`U`, `nU`, `GU`,
`IsStart`) are the paper's *blocks*; the stopping level `τ` is the stopping cell `E`.  The
hypothesis `h18` of `good_positions` concerns only midlines of slope cells, i.e. grid lines of
level `≥ 1`, which is what Lemma 2.6 (`lem:boundary`) controls.

* `Halving/Segments/Base.lean` — finite flag space, dyadic slope tree (`FlagTree`), conditional
  cells, information, binary-entropy identity on a fork, fiberwise comparison.
* `Halving/Segments/Lemma4_4.lean` — Lemma 4.4: good positions; main result
  `Halving.Segments.FlagTree.good_positions`; also `infoP_ge_of_good` (information `≥ c_*` at a good
  position) and `goodAt_congr` (goodness is decided by `P` and the parent cell).
* `Halving/Segments/Units.lean` — §4.3 along one path: greedy units, segments, the selection `Sel`
  (the requirements of Proposition 4.5), the pathwise counting inequality `PathData.card_good_le`, offsets.
* `Halving/Segments/Maximal.lean` — (4.4): maximal inequality `FlagTree.max_ineq` and the
  excess bounds `FlagTree.E_exc_le`, `FlagTree.E_sum_exc_le`.
* `Halving/Segments/Selection.lean` — §4.3 main result `FlagTree.segments_main`, `FlagTree.exists_offset`,
  and the look-ahead requirement as in the proof of Proposition 4.5: the counts `n_t`
  (`PathData.nextCount`), `PathData.gapCount_eq_sum` (gap count `= ∑_{Q<t≤K} n_t`) and the limits
  `c_t` along a subsequence (`exists_subseq_tail`).
* `Halving/Segments/UnitProps.lean` — §4.3 unit and selection properties: `pair_info`,
  `FlagTree.seg_info_ge`, `FlagTree.nU_le`, `FlagTree.seg_ord_info_le`, `FlagTree.U_congr`,
  `FlagTree.sel_congr`.
-/
