module

public import Halving.Segments.Base
public import Halving.Segments.Lemma4_4
public import Halving.Segments.Path
public import Halving.Segments.Descendants
public import Halving.Segments.Selection
public import Halving.Segments.SegProps

/-!
# Lemma 4.4, §4.3

Paper: Lemma 4.4 (`lem:good`) is `FlagTree.good_positions` with `infoP_ge_of_good`, `goodAt_congr`;
Proposition 4.5 (`prop:segments`) is `FlagTree.segments_main` with `exists_offset` and
`exists_subseq_tail`, the selection `PathData.Sel` (which contains (3.4)) and `FlagTree.sel_congr`.
The stopping level `τ` is the stopping cell `E`.  The hypothesis `h18` of `good_positions`
concerns only midlines of slope cells, i.e. grid lines of level `≥ 1`, which is what Lemma 2.6
(`lem:boundary`) controls.

* `Halving/Segments/Base.lean` — finite flag space, dyadic slope tree (`FlagTree`), conditional
  cells, information, binary-entropy identity on a fork, fiberwise comparison.
* `Halving/Segments/Lemma4_4.lean` — Lemma 4.4: good positions; main result
  `Halving.Segments.FlagTree.good_positions`; also `infoP_ge_of_good` (information `≥ c_*` at a good
  position) and `goodAt_congr` (goodness is decided by `P` and the parent cell).
* `Halving/Segments/Path.lean` — §4.3 along one path: the segments cut at the major positions
  (`PathData.win`), the selection `PathData.Sel`, (3.4) on a segment with small exceptional
  information (`PathData.cover_of_small`), the pathwise counting `PathData.card_good_le`.
* `Halving/Segments/Descendants.lean` — the excess `Δ_i` of the information of `B` levels and
  `E ∑ Δ_i = O(L/B²)` (`FlagTree.E_sum_Dlt_le`).
* `Halving/Segments/Selection.lean` — Proposition 4.5: `FlagTree.segments_main`,
  `FlagTree.exists_offset`, `exists_subseq_tail`.
* `Halving/Segments/SegProps.lean` — `FlagTree.mc_congr`, `FlagTree.sel_congr`, `FlagTree.nM_le`.
-/
