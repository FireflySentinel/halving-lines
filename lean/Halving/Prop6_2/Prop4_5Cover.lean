import Halving.Segments.UnitProps

/-!
# Proposition 4.5: the selected segments satisfy (3.4), `a_l ≤ Λ₀ K` and `|good| ≥ g K`

This file proves the last paragraph of the proof of Proposition 4.5 (`prop:segments`, the
paragraph "We verify (eq:cover)") for one path `D : PathData` and one selected segment of units
`[j-K, j)` (`D.Sel K Q B g1 e e' j`, `Halving/Segments/Units.lean`).  Positions are absolute
depths `i < D.n`; the positions of the segment are `(range D.n).filter (D.InSeg K j)`; a family of
`J` pairwise disjoint intervals of `B` consecutive positions is given by the finset `F` of their
left endpoints (the same form as in `PathData.Cond_eq4_4`).

Main results (`Cl` is `C_λ`, `lam0Cov Cl e Q = max {1, C_λ + ε, C_λ (Q + 2)}` is `Λ₀`):

* `prop4_5_cover`: under the hypotheses below,
  (a) for every such family `F`,
      `∑_{segment} J ≤ |F| (B + 4 log₂ B) + ν K + Λ₀ · #{good positions of the segment outside ⋃ F}`
      (this is (3.4) with `a_* = a_l`, `Λ = Λ₀`);
  (b) `∑_{segment} J ≤ Λ₀ K` (`a_l ≤ Λ₀ K`);
  (c) `g1 K ≤ #{good positions of the segment}` (`|G| ≥ g K`).
* `prop4_5_cover_core`, `prop4_5_info_le_core`, `prop4_5_good_ge`: the same statements, with the
  per-unit bound on the ordinary information taken as a hypothesis `hunit` (no greedy units needed).

## Hypotheses and the sentences of the paper they stand for

* `hsel : D.Sel K Q B g1 e e' j`: the selection of the proof of Proposition 4.5, i.e.
  `K ≤ j`, `j < nU`, `GU j` ("the first position after it is good"),
  `g1 K ≤ #{good units in [j-K, j)}` ("at least `gK` ones in the preceding `K` blocks"),
  `nonOrdInfo ≤ e K` ("the total information outside ordinary positions of the segment is at most
  `εK`"), `#farSet ≤ e' K` ("all but `ε'K` blocks of the segment except the last `Q` have a one
  among the next `Q` blocks"), `Cond_eq4_4` (inequality (eq:ordinary):
  `J(B + 4 log B) + εK` for the ordinary positions in the union of the intervals).
* `hst : D.st = IsStart D.J maj`: the blocks ("a major position is a block by itself ... end a block
  as soon as its accumulated information reaches one bit").
* `hJ : ∀ i, 0 ≤ D.J i`: information is nonnegative.
* `hcl : 0 < cl`, `hJm : 0 ≤ Jmax`, `hord : D.ord i → cl ≤ D.J i ∧ D.J i ≤ Jmax`: "an ordinary
  position gives between `-log(1-λ)` and `log(1/λ)` bits".
* `hCl : (1/cl + 1) Jmax ≤ Cl`: "In each block the number of ordinary positions and their total
  information are bounded by a constant `C_λ`" (`seg_ord_info_le`: at most `1/c_λ + 1` ordinary
  positions per block, each with at most `Jmax` bits).  In the core version this is replaced by
  `hunit`: every unit of the segment carries ordinary information at most `Cl`.
* `hB : 1 ≤ B`: `B` is a positive integer ("for sufficiently large `B`").
* `he : 2 e ≤ ν / 4`: "Choose `2ε < ν/4`".
* `he' : Cl e' ≤ ν / 4`: "then `C_λ ε' < ν/4`".
* `hBK : Cl (Q + 2) ((Cl + e) K / B + 2) ≤ ν K / 2`: "For sufficiently large `B, K` the term
  `C_λ(Q+2)(J+2)` is at most `νK/2`", at the largest `J` that has to be considered
  ("we need only consider `JB ≤ (C_λ+ε)K`, since otherwise (eq:cover) is automatic").
  For a family with `|F| B > (C_λ + e) K` the bound (a) holds because the total information is at
  most `(C_λ + e) K` (part (b)).

The counting ("An uncovered ordinary position either belongs to one of the exceptional or final
blocks above, or has a good position within the next `Q` blocks.  In the latter case that good
position is uncovered or there is a left endpoint of an interval between the two positions")
is `cov_card_bad_le`: the units of the segment containing a position outside `⋃ F` number at most
`e' K + Q + (Q+1) u + (Q+2) |F|` (the `(Q+1)|F|` units with a left endpoint among the next `Q`
units, and the `|F|` units containing a right endpoint, are the "blocks cut by interval
endpoints"), so the ordinary information outside the union is at most
`C_λ (ε'K + Q + (Q+1)u + (Q+2)J) ≤ C_λ {ε'K + (Q+2)(u+J+2)}`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Prop6_2

open Finset Real Segments

/-- `Λ₀ = max {1, C_λ + ε, C_λ (Q + 2)}` of the proof of Proposition 4.5. -/
def lam0Cov (Cl e : ℝ) (Q : ℕ) : ℝ := max 1 (max (Cl + e) (Cl * ((Q : ℝ) + 2)))

theorem one_le_lam0Cov (Cl e : ℝ) (Q : ℕ) : 1 ≤ lam0Cov Cl e Q := le_max_left _ _

theorem add_le_lam0Cov (Cl e : ℝ) (Q : ℕ) : Cl + e ≤ lam0Cov Cl e Q :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem mul_le_lam0Cov (Cl e : ℝ) (Q : ℕ) : Cl * ((Q : ℝ) + 2) ≤ lam0Cov Cl e Q :=
  (le_max_right _ _).trans (le_max_right _ _)

/-! ## Counting units -/

/-- The `v ∈ [a, b)` with some `p ∈ s` such that `g p ∈ [v, v + Q]` number at most `(Q+1)|s|`. -/
theorem cov_card_near_le (a b Q : ℕ) (s : Finset ℕ) (g : ℕ → ℕ) :
    ((Ico a b).filter fun v => ∃ p ∈ s, v ≤ g p ∧ g p ≤ v + Q).card ≤ s.card * (Q + 1) := by
  have hsub : ((Ico a b).filter fun v => ∃ p ∈ s, v ≤ g p ∧ g p ≤ v + Q) ⊆
      s.biUnion fun p => Icc (g p - Q) (g p) := by
    intro v hv
    rw [mem_filter] at hv
    obtain ⟨p, hp, h1, h2⟩ := hv.2
    rw [mem_biUnion]
    exact ⟨p, hp, mem_Icc.2 ⟨by omega, h1⟩⟩
  calc ((Ico a b).filter fun v => ∃ p ∈ s, v ≤ g p ∧ g p ≤ v + Q).card
      ≤ (s.biUnion fun p => Icc (g p - Q) (g p)).card := card_le_card hsub
    _ ≤ ∑ p ∈ s, (Icc (g p - Q) (g p)).card := card_biUnion_le
    _ ≤ ∑ p ∈ s, (Q + 1) := sum_le_sum fun p _ => by rw [Nat.card_Icc]; omega
    _ = s.card * (Q + 1) := by rw [sum_const, smul_eq_mul]

/-- **The units of the segment containing a position outside the union of the intervals.**
Such a unit `v` is one of the last `Q` units, or a unit of `farSet`, or has a good unit within
the next `Q` units; a good position `p` there is either outside the union (at most `Q+1` units
per such `p`), or lies in an interval `[t, t+B)` which either starts within `[v, v+Q]` (at most
`Q+1` units per `t`) or ends in `v` (one unit per `t`). -/
theorem cov_card_bad_le (D : PathData) (K Q B j : ℕ) (F W : Finset ℕ)
    (hW : W = F.biUnion fun t => Ico t (t + B)) {e' : ℝ}
    (hfar : ((D.farSet K Q j).card : ℝ) ≤ e' * K) :
    (((Ico (j - K) j).filter fun v => ∃ i ∈ unitSet D.st D.n v, i ∉ W).card : ℝ) ≤
      e' * K + Q + (Q + 1) * (((range D.n).filter fun i =>
        D.InSeg K j i ∧ D.good i ∧ i ∉ W).card : ℝ) + (Q + 2) * F.card := by
  set G := (range D.n).filter fun i => D.InSeg K j i ∧ D.good i ∧ i ∉ W with hG
  set Vb := (Ico (j - K) j).filter (fun v => ∃ i ∈ unitSet D.st D.n v, i ∉ W) with hVb
  set Bf := (Ico (j - K) j).filter (fun v => j ≤ v + Q) with hBf
  set C1 := (Ico (j - K) j).filter (fun v => ∃ p ∈ G, v ≤ U D.st p ∧ U D.st p ≤ v + Q) with hC1
  set C2 := (Ico (j - K) j).filter (fun v => ∃ t ∈ F, v ≤ U D.st t ∧ U D.st t ≤ v + Q) with hC2
  set C3 := (Ico (j - K) j).filter (fun v => ∃ t ∈ F, U D.st (t + B - 1) = v) with hC3
  have hsub : Vb ⊆ D.farSet K Q j ∪ Bf ∪ C1 ∪ C2 ∪ C3 := by
    intro v hv
    rw [hVb, mem_filter] at hv
    obtain ⟨hvS, i, hiU, hiW⟩ := hv
    have hvS' := mem_Ico.1 hvS
    simp only [unitSet, mem_filter, mem_range] at hiU
    obtain ⟨hin, hUi⟩ := hiU
    simp only [mem_union]
    by_cases hQ : j ≤ v + Q
    · left; left; left; right
      rw [hBf]; exact mem_filter.2 ⟨hvS, hQ⟩
    by_cases hng : D.NoGood Q v
    · left; left; left; left
      unfold PathData.farSet
      exact mem_filter.2 ⟨hvS, by omega, hng⟩
    unfold PathData.NoGood at hng
    push Not at hng
    obtain ⟨w, hw, p, hpn, hUp, hgp⟩ := hng
    have hw' := mem_Icc.1 hw
    have hpseg : D.InSeg K j p := by unfold PathData.InSeg; omega
    by_cases hpW : p ∈ W
    · rw [hW, mem_biUnion] at hpW
      obtain ⟨t, ht, hpt⟩ := hpW
      have hpt' := mem_Ico.1 hpt
      have hit : ¬ (t ≤ i ∧ i < t + B) := fun h =>
        hiW (by rw [hW]; exact mem_biUnion.2 ⟨t, ht, mem_Ico.2 h⟩)
      by_cases hlt : i < t
      · left; right
        rw [hC2]
        refine mem_filter.2 ⟨hvS, t, ht, ?_, ?_⟩
        · have := U_mono D.st hlt.le; omega
        · have := U_mono D.st hpt'.1; omega
      · have hti : t + B ≤ i := by
          by_contra hc
          exact hit ⟨by omega, by omega⟩
        right
        rw [hC3]
        refine mem_filter.2 ⟨hvS, t, ht, ?_⟩
        have h1 := U_mono D.st (show p ≤ t + B - 1 by omega)
        have h2 := U_mono D.st (show t + B - 1 ≤ i by omega)
        omega
    · left; left; right
      rw [hC1]
      have hpG : p ∈ G := by
        rw [hG]; exact mem_filter.2 ⟨mem_range.2 hpn, hpseg, hgp, hpW⟩
      exact mem_filter.2 ⟨hvS, p, hpG, by omega, by omega⟩
  have hBfc : Bf.card ≤ Q := by
    calc Bf.card ≤ (Ico (j - Q) j).card := by
          apply card_le_card
          intro v hv
          rw [hBf, mem_filter, mem_Ico] at hv
          rw [mem_Ico]; omega
      _ ≤ Q := by rw [Nat.card_Ico]; omega
  have hC1c : C1.card ≤ G.card * (Q + 1) := by rw [hC1]; exact cov_card_near_le _ _ Q G (U D.st)
  have hC2c : C2.card ≤ F.card * (Q + 1) := by rw [hC2]; exact cov_card_near_le _ _ Q F (U D.st)
  have hC3c : C3.card ≤ F.card := by
    calc C3.card ≤ (F.image fun t => U D.st (t + B - 1)).card := by
          apply card_le_card
          intro v hv
          rw [hC3, mem_filter] at hv
          obtain ⟨-, t, ht, h⟩ := hv
          exact mem_image.2 ⟨t, ht, h⟩
      _ ≤ F.card := card_image_le
  have hU5 : (D.farSet K Q j ∪ Bf ∪ C1 ∪ C2 ∪ C3).card ≤
      (D.farSet K Q j).card + Bf.card + C1.card + C2.card + C3.card := by
    have := card_union_le (D.farSet K Q j ∪ Bf ∪ C1 ∪ C2) C3
    have := card_union_le (D.farSet K Q j ∪ Bf ∪ C1) C2
    have := card_union_le (D.farSet K Q j ∪ Bf) C1
    have := card_union_le (D.farSet K Q j) Bf
    omega
  have hVc : (Vb.card : ℝ) ≤
      (D.farSet K Q j).card + Bf.card + C1.card + C2.card + C3.card := by
    exact_mod_cast (card_le_card hsub).trans hU5
  have r1 : (Bf.card : ℝ) ≤ Q := by exact_mod_cast hBfc
  have r2 : (C1.card : ℝ) ≤ G.card * ((Q : ℝ) + 1) := by exact_mod_cast hC1c
  have r3 : (C2.card : ℝ) ≤ F.card * ((Q : ℝ) + 1) := by exact_mod_cast hC2c
  have r4 : (C3.card : ℝ) ≤ F.card := by exact_mod_cast hC3c
  linarith

/-! ## Splitting the information of the segment -/

theorem cov_nonOrd_eq (D : PathData) (K j : ℕ) :
    D.nonOrdInfo K j =
      ∑ i ∈ (range D.n).filter (D.InSeg K j), (if ¬ D.ord i then D.J i else 0) := by
  unfold PathData.nonOrdInfo
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases a1 : D.InSeg K j i <;> by_cases a2 : D.ord i <;> simp [a1, a2]

theorem cov_total_eq (D : PathData) (K j : ℕ) :
    ∑ i ∈ (range D.n).filter (D.InSeg K j), D.J i =
      D.nonOrdInfo K j + ∑ i ∈ (range D.n).filter (D.InSeg K j), (if D.ord i then D.J i else 0) := by
  rw [cov_nonOrd_eq, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : D.ord i <;> simp [a]

theorem cov_ord_split (D : PathData) (W s : Finset ℕ) :
    ∑ i ∈ s, (if D.ord i then D.J i else 0) =
      ∑ i ∈ s, (if D.ord i ∧ i ∈ W then D.J i else 0) +
        ∑ i ∈ s, (if D.ord i ∧ i ∉ W then D.J i else 0) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases a1 : D.ord i <;> by_cases a2 : i ∈ W <;> simp [a1, a2]

/-- The ordinary information of a segment of `K` units, from a per-unit bound. -/
theorem cov_ord_seg_le (D : PathData) (K j : ℕ) (hKj : K ≤ j) {Cl : ℝ}
    (hunit : ∀ v ∈ Ico (j - K) j, ∑ i ∈ (unitSet D.st D.n v).filter D.ord, D.J i ≤ Cl) :
    ∑ i ∈ (range D.n).filter (D.InSeg K j), (if D.ord i then D.J i else 0) ≤ K * Cl := by
  rw [D.sum_seg_eq K j hKj]
  calc ∑ v ∈ Ico (j - K) j, ∑ i ∈ unitSet D.st D.n v, (if D.ord i then D.J i else 0)
      ≤ ∑ v ∈ Ico (j - K) j, Cl := sum_le_sum fun v hv => by rw [← sum_filter]; exact hunit v hv
    _ = K * Cl := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show j - (j - K) = K by omega]

/-- The ordinary information inside the union of the intervals is the left side of (4.4). -/
theorem cov_ordW_le (D : PathData) (K j B : ℕ) (F W : Finset ℕ)
    (hW : W = F.biUnion fun t => Ico t (t + B)) (hJ : ∀ i, 0 ≤ D.J i)
    (hF2 : ∀ t ∈ F, ∀ t' ∈ F, t < t' → t + B ≤ t') :
    ∑ i ∈ (range D.n).filter (D.InSeg K j), (if D.ord i ∧ i ∈ W then D.J i else 0) ≤
      ∑ t ∈ F, ∑ i ∈ (Ico t (t + B)).filter D.ord, D.J i := by
  have hdisj : (↑F : Set ℕ).PairwiseDisjoint fun t => (Ico t (t + B)).filter D.ord := by
    intro t ht t' ht' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [mem_filter, mem_Ico] at hk hk'
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := hF2 t ht t' ht' hl; omega
    · have := hF2 t' ht' t ht hl; omega
  rw [← sum_biUnion hdisj, ← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [mem_filter] at hi
    obtain ⟨-, hord, hiW⟩ := hi
    rw [hW, mem_biUnion] at hiW
    obtain ⟨t, ht, hit⟩ := hiW
    exact mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨hit, hord⟩⟩
  · intro i _ _; exact hJ i

/-- The ordinary information outside `W` is at most `C_λ` times the number of units of the
segment containing a position outside `W`. -/
theorem cov_ordOut_le (D : PathData) (K j : ℕ) (W : Finset ℕ) (hJ : ∀ i, 0 ≤ D.J i)
    (hKj : K ≤ j) {Cl : ℝ}
    (hunit : ∀ v ∈ Ico (j - K) j, ∑ i ∈ (unitSet D.st D.n v).filter D.ord, D.J i ≤ Cl) :
    ∑ i ∈ (range D.n).filter (D.InSeg K j), (if D.ord i ∧ i ∉ W then D.J i else 0) ≤
      Cl * (((Ico (j - K) j).filter fun v => ∃ i ∈ unitSet D.st D.n v, i ∉ W).card : ℝ) := by
  rw [D.sum_seg_eq K j hKj]
  have h1 : ∀ v ∈ Ico (j - K) j,
      ∑ i ∈ unitSet D.st D.n v, (if D.ord i ∧ i ∉ W then D.J i else 0) ≤
        if (∃ i ∈ unitSet D.st D.n v, i ∉ W) then Cl else 0 := by
    intro v hv
    split_ifs with hex
    · calc ∑ i ∈ unitSet D.st D.n v, (if D.ord i ∧ i ∉ W then D.J i else 0)
          ≤ ∑ i ∈ unitSet D.st D.n v, (if D.ord i then D.J i else 0) :=
            sum_le_sum fun i _ => by
              by_cases a1 : D.ord i <;> by_cases a2 : i ∈ W <;> simp [a1, a2, hJ i]
        _ = ∑ i ∈ (unitSet D.st D.n v).filter D.ord, D.J i := by rw [sum_filter]
        _ ≤ Cl := hunit v hv
    · push Not at hex
      refine le_of_eq (sum_eq_zero fun i hi => ?_)
      have hn : ¬ (D.ord i ∧ i ∉ W) := fun h => h.2 (hex i hi)
      simp only [hn, ite_false]
  calc ∑ v ∈ Ico (j - K) j, ∑ i ∈ unitSet D.st D.n v, (if D.ord i ∧ i ∉ W then D.J i else 0)
      ≤ ∑ v ∈ Ico (j - K) j, (if (∃ i ∈ unitSet D.st D.n v, i ∉ W) then Cl else 0) :=
        sum_le_sum h1
    _ = Cl * (((Ico (j - K) j).filter fun v => ∃ i ∈ unitSet D.st D.n v, i ∉ W).card : ℝ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-! ## The three statements -/

/-- **(3.4) for a selected segment** (core form: per-unit ordinary information at most `Cl`). -/
theorem prop4_5_cover_core (D : PathData) {K Q B j : ℕ} {g1 e e' ν Cl : ℝ}
    (hsel : D.Sel K Q B g1 e e' j) (hJ : ∀ i, 0 ≤ D.J i) (hB : 1 ≤ B) (hCl : 0 ≤ Cl)
    (hunit : ∀ v ∈ Ico (j - K) j, ∑ i ∈ (unitSet D.st D.n v).filter D.ord, D.J i ≤ Cl)
    (he : 2 * e ≤ ν / 4) (he' : Cl * e' ≤ ν / 4)
    (hBK : Cl * ((Q : ℝ) + 2) * ((Cl + e) * K / B + 2) ≤ ν * K / 2)
    (F : Finset ℕ) (hF1 : ∀ t ∈ F, ∀ i ∈ Ico t (t + B), i < D.n ∧ D.InSeg K j i)
    (hF2 : ∀ t ∈ F, ∀ t' ∈ F, t < t' → t + B ≤ t') :
    ∑ i ∈ (range D.n).filter (D.InSeg K j), D.J i ≤
      F.card * ((B : ℝ) + 4 * logb 2 B) + ν * K +
        lam0Cov Cl e Q * (((range D.n).filter fun i =>
          D.InSeg K j i ∧ D.good i ∧ i ∉ F.biUnion fun t => Ico t (t + B)).card : ℝ) := by
  obtain ⟨hKj, -, -, -, hnon, hfar, hc4⟩ := hsel
  unfold PathData.Cond_eq4_4 at hc4
  have hOWc := hc4 F hF1 hF2
  generalize hW : F.biUnion (fun t => Ico t (t + B)) = W
  have hT := cov_total_eq D K j
  have hO := cov_ord_split D W ((range D.n).filter (D.InSeg K j))
  have hOW := (cov_ordW_le D K j B F W hW.symm hJ hF2).trans hOWc
  have hOout := cov_ordOut_le D K j W hJ hKj hunit
  have hVb := cov_card_bad_le D K Q B j F W hW.symm hfar
  have hOall := cov_ord_seg_le D K j hKj hunit
  have hN0 : 0 ≤ D.nonOrdInfo K j := by
    unfold PathData.nonOrdInfo
    exact sum_nonneg fun i _ => by split_ifs <;> simp [hJ]
  set u : ℝ := (((range D.n).filter fun i => D.InSeg K j i ∧ D.good i ∧ i ∉ W).card : ℝ)
    with hu
  have hu0 : 0 ≤ u := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hF0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hlog : 0 ≤ logb 2 (B : ℝ) := logb_nonneg one_lt_two (by exact_mod_cast hB)
  have hOout' : ∑ i ∈ (range D.n).filter (D.InSeg K j), (if D.ord i ∧ i ∉ W then D.J i else 0) ≤
      Cl * (e' * K + Q + (Q + 1) * u + (Q + 2) * F.card) :=
    hOout.trans (mul_le_mul_of_nonneg_left hVb hCl)
  have h2 : 2 * e * K ≤ ν / 4 * K := mul_le_mul_of_nonneg_right he hK0
  by_cases hcase : (F.card : ℝ) * B ≤ (Cl + e) * K
  · have hFle : (F.card : ℝ) ≤ (Cl + e) * K / B := by rw [le_div_iff₀ hBpos]; exact hcase
    have hCQ : 0 ≤ Cl * ((Q : ℝ) + 2) := by positivity
    have h1 : Cl * ((Q : ℝ) + 2) * (F.card + 2) ≤ ν * K / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith) hCQ).trans hBK
    have h3 : Cl * e' * K ≤ ν / 4 * K := mul_le_mul_of_nonneg_right he' hK0
    have h4 : Cl * ((Q : ℝ) + 1) ≤ lam0Cov Cl e Q :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) hCl) (mul_le_lam0Cov Cl e Q)
    have h5 : Cl * ((Q : ℝ) + 1) * u ≤ lam0Cov Cl e Q * u := mul_le_mul_of_nonneg_right h4 hu0
    have hClQ : 0 ≤ Cl * (Q : ℝ) := by positivity
    linarith
  · push Not at hcase
    have hcB : (F.card : ℝ) * B ≤ F.card * ((B : ℝ) + 4 * logb 2 B) :=
      mul_le_mul_of_nonneg_left (by linarith) hF0
    have hLu : 0 ≤ lam0Cov Cl e Q * u :=
      mul_nonneg (le_trans zero_le_one (one_le_lam0Cov Cl e Q)) hu0
    linarith

/-- **`a_l ≤ Λ₀ K`** (core form). -/
theorem prop4_5_info_le_core (D : PathData) {K Q B j : ℕ} {g1 e e' Cl : ℝ}
    (hsel : D.Sel K Q B g1 e e' j)
    (hunit : ∀ v ∈ Ico (j - K) j, ∑ i ∈ (unitSet D.st D.n v).filter D.ord, D.J i ≤ Cl) :
    ∑ i ∈ (range D.n).filter (D.InSeg K j), D.J i ≤ lam0Cov Cl e Q * K := by
  obtain ⟨hKj, -, -, -, hnon, -, -⟩ := hsel
  have hT := cov_total_eq D K j
  have hOall := cov_ord_seg_le D K j hKj hunit
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h := mul_le_mul_of_nonneg_right (add_le_lam0Cov Cl e Q) hK0
  linarith

/-- **A selected segment has at least `g1 K` good positions.** -/
theorem prop4_5_good_ge (D : PathData) {K Q B j : ℕ} {g1 e e' : ℝ}
    (hsel : D.Sel K Q B g1 e e' j) :
    g1 * K ≤ (((range D.n).filter fun i => D.InSeg K j i ∧ D.good i).card : ℝ) := by
  obtain ⟨hKj, -, -, hg, -⟩ := hsel
  refine hg.trans ?_
  have hsub : (Ico (j - K) j).filter D.GU ⊆
      ((range D.n).filter fun i => D.InSeg K j i ∧ D.good i).image (U D.st) := by
    intro v hv
    rw [mem_filter, mem_Ico] at hv
    obtain ⟨⟨h1, h2⟩, p, hpn, hUp, hgp⟩ := hv
    rw [mem_image]
    refine ⟨p, mem_filter.2 ⟨mem_range.2 hpn, ?_, hgp⟩, hUp⟩
    unfold PathData.InSeg; omega
  exact_mod_cast (card_le_card hsub).trans card_image_le

/-- For greedy units, every unit of the segment carries ordinary information at most
`(1/c_λ + 1) J_max ≤ C_λ`. -/
theorem cov_unit_bound (D : PathData) (maj : ℕ → Prop) (hst : D.st = IsStart D.J maj)
    (hJ : ∀ i, 0 ≤ D.J i) {cl Jmax Cl : ℝ} (hcl : 0 < cl) (hJm : 0 ≤ Jmax)
    (hord : ∀ i, D.ord i → cl ≤ D.J i ∧ D.J i ≤ Jmax) (hCl : (1 / cl + 1) * Jmax ≤ Cl)
    {K j : ℕ} (hj : j ≤ D.nU) :
    ∀ v ∈ Ico (j - K) j, ∑ i ∈ (unitSet D.st D.n v).filter D.ord, D.J i ≤ Cl := by
  intro v hv
  have hv' : v < D.nU := by have := (mem_Ico.1 hv).2; omega
  calc ∑ i ∈ (unitSet D.st D.n v).filter D.ord, D.J i
      ≤ ∑ i ∈ (unitSet D.st D.n v).filter D.ord, Jmax :=
        sum_le_sum fun i hi => (hord i (mem_filter.1 hi).2).2
    _ = (((unitSet D.st D.n v).filter D.ord).card : ℝ) * Jmax := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (1 / cl + 1) * Jmax :=
        mul_le_mul_of_nonneg_right
          (D.unit_ord_card_le maj hst hJ hcl (fun i h => (hord i h).1) hv') hJm
    _ ≤ Cl := hCl

/-- **Proposition 4.5, the verification of (3.4)** for a selected segment `[j-K, j)` of greedy
units: (a) (3.4) with `a_* = a_l` and `Λ = Λ₀`, (b) `a_l ≤ Λ₀ K`, (c) at least `g1 K` good
positions.  Here `Λ₀ = lam0Cov Cl e Q = max {1, C_λ + ε, C_λ (Q+2)}`. -/
theorem prop4_5_cover (D : PathData) (maj : ℕ → Prop) (hst : D.st = IsStart D.J maj)
    (hJ : ∀ i, 0 ≤ D.J i) {cl Jmax Cl : ℝ} (hcl : 0 < cl) (hJm : 0 ≤ Jmax)
    (hord : ∀ i, D.ord i → cl ≤ D.J i ∧ D.J i ≤ Jmax) (hCl : (1 / cl + 1) * Jmax ≤ Cl)
    {K Q B j : ℕ} {g1 e e' ν : ℝ} (hsel : D.Sel K Q B g1 e e' j) (hB : 1 ≤ B)
    (he : 2 * e ≤ ν / 4) (he' : Cl * e' ≤ ν / 4)
    (hBK : Cl * ((Q : ℝ) + 2) * ((Cl + e) * K / B + 2) ≤ ν * K / 2) :
    (∀ F : Finset ℕ, (∀ t ∈ F, ∀ i ∈ Ico t (t + B), i < D.n ∧ D.InSeg K j i) →
      (∀ t ∈ F, ∀ t' ∈ F, t < t' → t + B ≤ t') →
      ∑ i ∈ (range D.n).filter (D.InSeg K j), D.J i ≤
        F.card * ((B : ℝ) + 4 * logb 2 B) + ν * K +
          lam0Cov Cl e Q * (((range D.n).filter fun i =>
            D.InSeg K j i ∧ D.good i ∧ i ∉ F.biUnion fun t => Ico t (t + B)).card : ℝ)) ∧
    ∑ i ∈ (range D.n).filter (D.InSeg K j), D.J i ≤ lam0Cov Cl e Q * K ∧
    g1 * K ≤ (((range D.n).filter fun i => D.InSeg K j i ∧ D.good i).card : ℝ) := by
  have hj : j ≤ D.nU := by
    obtain ⟨-, hjn, -⟩ := hsel
    exact hjn.le
  have hunit := cov_unit_bound D maj hst hJ hcl hJm hord hCl (K := K) hj
  have hCl0 : 0 ≤ Cl := le_trans (by positivity) hCl
  exact ⟨fun F hF1 hF2 => prop4_5_cover_core D hsel hJ hB hCl0 hunit he he' hBK F hF1 hF2,
    prop4_5_info_le_core D hsel hunit, prop4_5_good_ge D hsel⟩

end Prop6_2
end Halving
