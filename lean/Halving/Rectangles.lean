module

public import Halving.Rectangles.Prob
public import Halving.Rectangles.PathInfo
public import Halving.Rectangles.Lemma6_1
public import Halving.Rectangles.Grid
public import Halving.Rectangles.Rules

/-!
# §6.1, §6.2 of the paper (spatial grid rules and information; the path end)

Files:

* `Halving.Rectangles.Prob` — finite probability: atoms, chain rule, tower identity, the likelihood-ratio
  bound (2.5) in product form (tail, expectation, one step, positive part).
* `Halving.Rectangles.Rules` — §6.1: every history atom is `{S ∈ I} ∩ {P ∈ U}` and, given the atom and `P`,
  the slope has its law given `P` and `S ∈ I`; the scales of §6.1.
* `Halving.Rectangles.Grid` — §6.1: the spatial grid of a selected segment: every path stops, leaves are
  disjoint, at most `2^{CD}` ordinary leaves and `4^{b₀}` extra rectangles, fewer than `2^D`
  centers, the center of the parent of a leaf of information `> CD` lies in another child, at
  most four such leaves per center and parent depth, the record count `≤ 2^{CD+2(b₀+1)}`; the
  shifted dyadic grid satisfies the hypotheses.
* `Halving.Rectangles.PathInfo` — §6.1: `ℓ = t + v + z`, (6.5); §6.2: (6.4) from (5.1), (5.4), (5.3) and (2.5).
* `Halving.Rectangles.Lemma6_1` — §6.2: the bound for `z` in the proof of Lemma 6.1, the algebra after (5.2), the path end theorem `path_end` giving
  `ℓ ≤ a₂L` off an event of small probability and (6.2), and the absence of indivisible heavy
  atoms off the exceptions.

This file adds the choice of `s = x = ηL` in `path_end` and the `o(L)` bound of the error in (6.2).
-/
