module

public import Halving.MutualInfo.Info
public import Halving.MutualInfo.Numeric
public import Halving.MutualInfo.Tree
public import Halving.MutualInfo.Weights
public import Halving.MutualInfo.Lemma3_3

/-!
# §6.3, Lemma 3.3 of the paper (horizontal sampling and pairing; the mutual information needed
for local conditional independence)

Equation, lemma and section numbers are those of the paper (`halving_lines.tex`).  The companion
flag is the second flag of the paper.

Files (all in namespace `Halving.MutualInfo`):

* `Halving.MutualInfo.Info`: finite measure spaces, pointwise information, `condEnt`, `cmi`, `klCond`,
  `condExp`; the comparison (2.5) (`gibbs`, `tail_bound`, `tail_bound_logb`, `condInfo_tail`),
  `cmi_eq_sub`, `cmi_nonneg`, `condEnt_anti`, `condEnt_le_logb_card`, `sum_klCond` (the averaged
  divergence is the conditional mutual information), `klCond_nonneg`, `sum_condExp`,
  `markov_weighted`.
* `Halving.MutualInfo.Numeric`: the scale distribution of §6.1, the origin-end density `origin_density`, `secondFlag_factor`,
  `heavy_side_le`, the lower bound for both horizontal children `child_lower`, `eq6_6_fraction`, `segment_const`, `total_rel`,
  `choose_R_K`.
* `Halving.MutualInfo.Weights` (§6.3): `bad_weight_le`, `avg_counted_le`, `secondFlag_density`,
  `horizontal_info_le_leaf`, the second exclusion in the proof of Proposition 6.2 (`prop6_2_px_sum`,
  `prop6_2_px_small`), the third exclusion (6.6) (`binary_label_tail`),
  the pairing (the first exclusion in the proof of Proposition 6.2 as `secondFlag_sep_x`, then `secondFlag_sep`, `fine_cells_sep`,
  `pair_close`).
* `Halving.MutualInfo.Tree` (the entropy bound in the proof of Lemma 3.3): `DyadicTree.sum_went_heavyPair_le`, `DyadicTree.card_heavyPair_le`,
  `ofCells`, `sum_restrict_condInfo_eq`.
* `Halving.MutualInfo.Lemma3_3` (Lemma 3.3): `sum_cmi_le` (the telescoping behind (3.10), (3.11)), `first_terms_le`,
  `second_term_le`, `second_terms_le`, `weighted_count_le`, `lemma3_3_count`.

This file adds `lemma3_3_relative`: with `c = 2C/Z + 1/ln 2` and `L = B + r`, the bound of
`lemma3_3_count`, times at most `C₇ 𝒩` segments, is at most `ε₂ W_* K` (`W_* = D̄ 𝒩`) once `R`
and then `K` are large.
-/
