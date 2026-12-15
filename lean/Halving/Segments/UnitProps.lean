import Halving.Segments.Selection

/-!
# §4.3: properties of the time units and of the selection

* `unit_interval`: every unit is an interval of positions starting at a unit start.
* For the greedy units (`IsStart J maj`), with `J ≥ 0` and `J ≥ c₀` at major positions:
  - `pair_info`: two adjacent units carry information at least `c_t = min 1 c₀`;
  - `seg_info_ge`: the segment of units `[j-K, j)` carries information at least `⌊K/2⌋ c_t`
    (hence at least `c_t K / 3` for `K ≥ 2`);
  - `nU_le`: the number of units is at most `2Θ/c_t + 2` when the information of the positions
    before the last one is less than `Θ`;
  - `unit_ord_card_le`, `seg_ord_info_le`: a unit contains at most `1/c_λ + 1` ordinary
    positions (`J ≥ c_λ > 0` there), so the ordinary information of a segment of `K` units is at
    most `K (1/c_λ + 1) Jmax`.
* `PathData.sel_congr` and `FlagTree.sel_congr`: whether the segment ending before the good unit
  at position `p` is selected depends only on `P` and the level-`p` slope prefix.
-/

namespace Halving.Segments

open Finset Real
open scoped Classical

noncomputable section

/-! ## Units of an arbitrary start predicate -/

section Count

variable (st : ℕ → Prop)

theorem U_succ (h0 : st 0) (i : ℕ) : U st (i + 1) = U st i + if st (i + 1) then 1 else 0 := by
  unfold U
  rw [cnt_succ st (i + 1)]
  have := cnt_pos st h0 i
  split_ifs <;> omega

theorem U_zero (h0 : st 0) : U st 0 = 0 := by
  unfold U; rw [cnt_succ]; simp [cnt, h0]

theorem cnt_zero : cnt st 0 = 0 := by simp [cnt]

theorem U_last (h0 : st 0) {n : ℕ} (hn : 0 < n) : U st (n - 1) = cnt st n - 1 := by
  unfold U; rw [Nat.sub_add_cancel hn]

/-- Every unit index below the number of units is attained by a position. -/
theorem exists_U_eq (h0 : st 0) {n u : ℕ} (hu : u < cnt st n) : ∃ i < n, U st i = u := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, cnt_zero] at hu; omega
    · exact h
  have hex : ∃ i, u + 1 ≤ cnt st (i + 1) := ⟨n - 1, by rw [Nat.sub_add_cancel hn]; omega⟩
  set p := Nat.find hex with hp
  have hP : u + 1 ≤ cnt st (p + 1) := Nat.find_spec hex
  have hpn : p ≤ n - 1 := Nat.find_min' hex (by rw [Nat.sub_add_cancel hn]; omega)
  refine ⟨p, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos p with h | h
  · have h1 : cnt st (0 + 1) = 1 := by rw [cnt_succ]; simp [cnt, h0]
    rw [h] at hP
    unfold U; rw [h, h1]; omega
  · have hmin : ¬ (u + 1 ≤ cnt st (p - 1 + 1)) := Nat.find_min hex (by omega)
    rw [Nat.sub_add_cancel h] at hmin
    have h2 := cnt_succ st p
    unfold U
    split_ifs at h2 <;> omega

/-- The first position of a unit is a unit start, and earlier positions lie in earlier units. -/
theorem exists_first (h0 : st 0) {n u : ℕ} (hu : u < cnt st n) :
    ∃ s < n, st s ∧ U st s = u ∧ ∀ i < s, U st i < u := by
  have hex : ∃ i, i < n ∧ U st i = u := exists_U_eq st h0 hu
  set s := Nat.find hex
  obtain ⟨hsn, hsu⟩ := Nat.find_spec hex
  have hmin : ∀ i < s, U st i < u := by
    intro i hi
    have h1 : ¬ (i < n ∧ U st i = u) := Nat.find_min hex hi
    have h2 := U_mono st hi.le
    rw [hsu] at h2
    have : U st i ≠ u := fun h => h1 ⟨by omega, h⟩
    omega
  refine ⟨s, hsn, ?_, hsu, hmin⟩
  rcases Nat.eq_zero_or_pos s with h | h
  · rw [h]; exact h0
  · have h1 := hmin (s - 1) (by omega)
    have h2 := U_succ st h0 (s - 1)
    rw [Nat.sub_add_cancel h, hsu] at h2
    by_contra hst
    rw [if_neg hst] at h2
    omega

/-- The positions of a unit. -/
def unitSet (n u : ℕ) : Finset ℕ := (range n).filter fun i => U st i = u

theorem unit_interval (h0 : st 0) {n u : ℕ} (hu : u < cnt st n) :
    ∃ s e, s ≤ e ∧ e < n ∧ st s ∧ unitSet st n u = Icc s e ∧
      (∀ i, s < i → i ≤ e → ¬ st i) ∧ (e + 1 < n → st (e + 1)) := by
  obtain ⟨s, hsn, hst, hsu, hmin⟩ := exists_first st h0 hu
  have hne : (unitSet st n u).Nonempty := ⟨s, mem_filter.2 ⟨mem_range.2 hsn, hsu⟩⟩
  set e := (unitSet st n u).max' hne
  have he : e ∈ unitSet st n u := max'_mem _ hne
  have he' := mem_filter.1 he
  have hse : s ≤ e := le_max' _ s (mem_filter.2 ⟨mem_range.2 hsn, hsu⟩)
  have hUe : U st e = u := he'.2
  refine ⟨s, e, hse, mem_range.1 he'.1, hst, ?_, ?_, ?_⟩
  · ext i
    simp only [unitSet, mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨hin, hiu⟩
      refine ⟨?_, le_max' _ i (mem_filter.2 ⟨mem_range.2 hin, hiu⟩)⟩
      by_contra h
      have := hmin i (by omega); omega
    · rintro ⟨h1, h2⟩
      have a1 := U_mono st h1
      have a2 := U_mono st h2
      refine ⟨by have := mem_range.1 he'.1; omega, by omega⟩
  · intro i h1 h2 hsti
    have a1 := U_succ st h0 (i - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i), if_pos hsti] at a1
    have a2 := U_mono st (show s ≤ i - 1 by omega)
    have a3 := U_mono st h2
    omega
  · intro hen
    by_contra hst'
    have a1 := U_succ st h0 e
    rw [if_neg hst', hUe] at a1
    have : e + 1 ≤ e := le_max' _ (e + 1) (mem_filter.2 ⟨mem_range.2 hen, a1⟩)
    omega

end Count

/-! ## Greedy units -/

section Greedy

variable (J : ℕ → ℝ) (maj : ℕ → Prop)

/-- The information accumulated in a unit is the sum over its positions so far. -/
theorem acc_eq_sum {s i : ℕ} (hs : IsStart J maj s) (hsi : s ≤ i)
    (hno : ∀ k, s < k → k ≤ i → ¬ IsStart J maj k) : acc J maj i = ∑ k ∈ Icc s i, J k := by
  induction i, hsi using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton]
    cases s with
    | zero => exact acc_zero J maj
    | succ s => rw [acc_succ, if_pos hs, zero_add]
  | succ i hsi ih =>
    rw [acc_succ, if_neg (hno (i + 1) (by omega) le_rfl),
      ih fun k h1 h2 => hno k h1 (by omega), sum_Icc_succ_top (by omega)]

variable {n : ℕ} (hJ : ∀ i, 0 ≤ J i) {c0 : ℝ} (hmaj : ∀ i, maj i → c0 ≤ J i)
include hJ hmaj

/-- **Two adjacent units carry information at least `min 1 c₀`.** -/
theorem pair_info {u : ℕ} (hu : u + 1 < cnt (IsStart J maj) n) :
    min 1 c0 ≤ ∑ i ∈ unitSet (IsStart J maj) n u, J i +
      ∑ i ∈ unitSet (IsStart J maj) n (u + 1), J i := by
  set st := IsStart J maj
  have h0 : st 0 := isStart_zero J maj
  have hnn : ∀ v, 0 ≤ ∑ i ∈ unitSet st n v, J i := fun v => sum_nonneg fun i _ => hJ i
  obtain ⟨s, e, hse, hen, hst, hset, hno, hnext⟩ := unit_interval st h0 (show u < cnt st n by omega)
  obtain ⟨s', hs'n, hst', hs'u, hmin'⟩ := exists_first st h0 hu
  -- the next unit starts at `e + 1`
  have he1 : e + 1 < n := by
    by_contra h
    have : s' ∈ unitSet st n u ∨ s' ≤ e := by
      right; omega
    have hU := U_mono st (show s' ≤ e by omega)
    have hUe : U st e = u := by
      have : e ∈ unitSet st n u := by rw [hset]; exact mem_Icc.2 ⟨hse, le_rfl⟩
      exact (mem_filter.1 this).2
    omega
  have hUe1 : U st (e + 1) = u + 1 := by
    have hUe : U st e = u := by
      have : e ∈ unitSet st n u := by rw [hset]; exact mem_Icc.2 ⟨hse, le_rfl⟩
      exact (mem_filter.1 this).2
    rw [U_succ st h0 e, if_pos (hnext he1), hUe]
  have hmem1 : e + 1 ∈ unitSet st n (u + 1) := mem_filter.2 ⟨mem_range.2 he1, hUe1⟩
  have hmem0 : s ∈ unitSet st n u := by rw [hset]; exact mem_Icc.2 ⟨le_rfl, hse⟩
  by_cases hms : maj s
  · have := single_le_sum (fun i _ => hJ i) hmem0
    have := hmaj s hms
    have := hnn (u + 1)
    have := min_le_right 1 c0
    linarith
  by_cases hme : maj (e + 1)
  · have := single_le_sum (fun i _ => hJ i) hmem1
    have := hmaj (e + 1) hme
    have := hnn u
    have := min_le_right 1 c0
    linarith
  have hacc : 1 ≤ acc J maj e := by
    rcases (isStart_succ J maj e).1 (hnext he1) with h | h | h
    · exfalso
      rcases Nat.eq_or_lt_of_le hse with h' | h'
      · rw [← h'] at h; exact hms h
      · exact hno e h' le_rfl (isStart_of_maj J maj h)
    · exact absurd h hme
    · exact h
  rw [acc_eq_sum J maj hst hse (fun k h1 h2 => hno k h1 h2)] at hacc
  rw [hset]
  have := hnn (u + 1)
  have := min_le_left 1 c0
  linarith

theorem pairs_sum (a m : ℕ) (h : a + 2 * m ≤ cnt (IsStart J maj) n) :
    m * min 1 c0 ≤ ∑ u ∈ Ico a (a + 2 * m), ∑ i ∈ unitSet (IsStart J maj) n u, J i := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have h1 := pair_info J maj hJ hmaj (n := n) (u := a) (by omega)
    have h2 := ih (a + 2) (by omega)
    rw [show a + 2 * (m + 1) = (a + 2) + 2 * m by ring]
    rw [← sum_Ico_consecutive _ (show a ≤ a + 2 by omega) (show a + 2 ≤ a + 2 + 2 * m by omega)]
    rw [show Ico a (a + 2) = {a, a + 1} by ext x; simp [mem_Ico]; omega]
    rw [sum_pair (by omega)]
    push_cast
    linarith

end Greedy

/-! ## Segment information and the number of units -/

namespace PathData

variable (D : PathData)

/-- Information of the unit `u`. -/
def unitInfo (u : ℕ) : ℝ := ∑ i ∈ unitSet D.st D.n u, D.J i

theorem sum_seg_eq (K j : ℕ) (hKj : K ≤ j) (f : ℕ → ℝ) :
    ∑ i ∈ (range D.n).filter (D.InSeg K j), f i =
      ∑ u ∈ Ico (j - K) j, ∑ i ∈ unitSet D.st D.n u, f i := by
  rw [← sum_fiberwise_of_maps_to (g := U D.st) (t := Ico (j - K) j)]
  · refine sum_congr rfl fun u hu => ?_
    unfold unitSet
    congr 1
    ext i
    simp only [mem_filter, InSeg, mem_range]
    have := mem_Ico.1 hu
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega, by omega⟩, h2⟩
  · intro i hi
    have := (mem_filter.1 hi).2
    unfold InSeg at this
    rw [mem_Ico]; omega

/-- **Information of a complete segment.**  For greedy units, a segment of `K` units carries
information at least `⌊K/2⌋ · min 1 c₀`. -/
theorem seg_info_ge (maj : ℕ → Prop) (hst : D.st = IsStart D.J maj) (hJ : ∀ i, 0 ≤ D.J i)
    {c0 : ℝ} (hmaj : ∀ i, maj i → c0 ≤ D.J i) (K j : ℕ) (hKj : K ≤ j) (hj : j ≤ D.nU) :
    ((K / 2 : ℕ) : ℝ) * min 1 c0 ≤ ∑ i ∈ (range D.n).filter (D.InSeg K j), D.J i := by
  rw [D.sum_seg_eq K j hKj]
  have h1 := pairs_sum D.J maj hJ hmaj (n := D.n) (j - K) (K / 2) (by
    unfold nU at hj; rw [← hst]; omega)
  rw [← hst] at h1
  refine h1.trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu; rw [mem_Ico] at hu ⊢; omega
  · intro u _ _; exact sum_nonneg fun i _ => hJ i

/-- **Number of units.**  If the positions before the last carry information less than `Θ`,
there are at most `2Θ / min 1 c₀ + 2` units. -/
theorem nU_le (maj : ℕ → Prop) (hst : D.st = IsStart D.J maj) (hJ : ∀ i, 0 ≤ D.J i)
    {c0 : ℝ} (hc0 : 0 < c0) (hmaj : ∀ i, maj i → c0 ≤ D.J i) {Θ : ℝ}
    (hΘ : ∑ i ∈ range (D.n - 1), D.J i < Θ) :
    (D.nU : ℝ) ≤ 2 * Θ / min 1 c0 + 2 := by
  have hct : 0 < min 1 c0 := lt_min one_pos hc0
  have h0 : D.st 0 := by rw [hst]; exact isStart_zero _ _
  have hΘ0 : 0 ≤ Θ := le_trans (sum_nonneg fun i _ => hJ i) hΘ.le
  set N := D.nU with hN
  rcases Nat.lt_or_ge N 2 with hsmall | hbig
  · have : (N : ℝ) ≤ 1 := by exact_mod_cast (show N ≤ 1 by omega)
    have : 0 ≤ 2 * Θ / min 1 c0 := by positivity
    linarith
  set m := (N - 1) / 2
  have hn : 0 < D.n := by
    by_contra h; push_neg at h
    have : D.n = 0 := by omega
    unfold nU at hN; rw [this, cnt_zero] at hN; omega
  have h1 := pairs_sum D.J maj hJ hmaj (n := D.n) 0 m (by unfold nU at hN; rw [← hst]; omega)
  rw [← hst] at h1
  -- units before the last one sit on positions before `n - 1`
  have h2 : ∑ u ∈ Ico 0 (0 + 2 * m), ∑ i ∈ unitSet D.st D.n u, D.J i ≤
      ∑ i ∈ range (D.n - 1), D.J i := by
    have hdisj : (↑(Ico 0 (0 + 2 * m)) : Set ℕ).PairwiseDisjoint (unitSet D.st D.n) := by
      intro u _ v _ huv
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi hi'
      exact huv ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2)
    rw [← sum_biUnion hdisj]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        rw [mem_biUnion] at hi
        obtain ⟨u, hu, hi⟩ := hi
        rw [unitSet, mem_filter] at hi
        rw [mem_range]
        by_contra hge
        have a1 := U_mono D.st (show D.n - 1 ≤ i by omega)
        rw [U_last D.st h0 hn] at a1
        rw [mem_Ico] at hu
        unfold nU at hN
        omega
      · intro i _ _; exact hJ i
  have h3 : (m : ℝ) * min 1 c0 < Θ := by linarith
  have h4 : ((N : ℝ) - 2) / 2 ≤ m := by
    have : 2 * m + 2 ≥ N := by omega
    have : (2 * m + 2 : ℝ) ≥ N := by exact_mod_cast this
    linarith
  have h5 : ((N : ℝ) - 2) / 2 * min 1 c0 ≤ m * min 1 c0 :=
    mul_le_mul_of_nonneg_right h4 hct.le
  have h6 : ((N : ℝ) - 2) * min 1 c0 ≤ 2 * Θ := by linarith
  have h7 : (N : ℝ) - 2 ≤ 2 * Θ / min 1 c0 := by rw [le_div_iff₀ hct]; linarith
  linarith

/-- **Ordinary positions per unit.**  If ordinary positions carry information at least
`cl > 0`, a unit has at most `1/cl + 1` ordinary positions. -/
theorem unit_ord_card_le (maj : ℕ → Prop) (hst : D.st = IsStart D.J maj) (hJ : ∀ i, 0 ≤ D.J i)
    {cl : ℝ} (hcl : 0 < cl) (hord : ∀ i, D.ord i → cl ≤ D.J i) {u : ℕ} (hu : u < D.nU) :
    (((unitSet D.st D.n u).filter D.ord).card : ℝ) ≤ 1 / cl + 1 := by
  have h0 : D.st 0 := by rw [hst]; exact isStart_zero _ _
  obtain ⟨s, e, hse, hen, hsts, hset, hno, -⟩ := unit_interval D.st h0 hu
  rw [hset]
  rcases Nat.eq_or_lt_of_le hse with h | h
  · rw [← h, Icc_self]
    have := card_le_card (filter_subset D.ord ({s} : Finset ℕ))
    rw [card_singleton] at this
    have : (((({s} : Finset ℕ)).filter D.ord).card : ℝ) ≤ 1 := by exact_mod_cast this
    have : 0 ≤ 1 / cl := by positivity
    linarith
  · -- the positions before `e` carry less than one bit
    have hnotst : ¬ IsStart D.J maj (e - 1 + 1) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ e), ← hst]; exact hno e h le_rfl
    have hacc : acc D.J maj (e - 1) < 1 := by
      by_contra hc
      exact hnotst ((isStart_succ D.J maj (e - 1)).2 (Or.inr (Or.inr (not_lt.1 hc))))
    rw [acc_eq_sum D.J maj (by rw [← hst]; exact hsts) (by omega)
      (fun k h1 h2 => by rw [← hst]; exact hno k h1 (by omega))] at hacc
    have hsplit : (Icc s e).filter D.ord ⊆ ((Icc s (e - 1)).filter D.ord) ∪ {e} := by
      intro i hi
      rw [mem_filter, mem_Icc] at hi
      rw [mem_union, mem_filter, mem_Icc, mem_singleton]
      by_cases hie : i = e
      · right; exact hie
      · left; exact ⟨⟨hi.1.1, by omega⟩, hi.2⟩
    have hc1 := card_le_card hsplit
    have hc2 := card_union_le ((Icc s (e - 1)).filter D.ord) {e}
    rw [card_singleton] at hc2
    have hmark : (((Icc s (e - 1)).filter D.ord).card : ℝ) * cl ≤ ∑ k ∈ Icc s (e - 1), D.J k := by
      calc (((Icc s (e - 1)).filter D.ord).card : ℝ) * cl
          = ∑ k ∈ (Icc s (e - 1)).filter D.ord, cl := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ (Icc s (e - 1)).filter D.ord, D.J k :=
            sum_le_sum fun k hk => hord k (mem_filter.1 hk).2
        _ ≤ ∑ k ∈ Icc s (e - 1), D.J k :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => hJ k
    have : (((Icc s (e - 1)).filter D.ord).card : ℝ) ≤ 1 / cl := by
      rw [le_div_iff₀ hcl]; linarith
    have : (((Icc s e).filter D.ord).card : ℝ) ≤ ((Icc s (e - 1)).filter D.ord).card + 1 := by
      exact_mod_cast (by omega)
    linarith

/-- **Ordinary information of a segment** of `K` units: at most `K (1/cl + 1) Jmax`. -/
theorem seg_ord_info_le (maj : ℕ → Prop) (hst : D.st = IsStart D.J maj) (hJ : ∀ i, 0 ≤ D.J i)
    {cl Jmax : ℝ} (hcl : 0 < cl) (hJm : 0 ≤ Jmax) (hord : ∀ i, D.ord i → cl ≤ D.J i ∧ D.J i ≤ Jmax)
    (K j : ℕ) (hKj : K ≤ j) (hj : j ≤ D.nU) :
    ∑ i ∈ (range D.n).filter (D.InSeg K j), (if D.ord i then D.J i else 0) ≤
      K * ((1 / cl + 1) * Jmax) := by
  rw [D.sum_seg_eq K j hKj]
  have hunit : ∀ u ∈ Ico (j - K) j,
      ∑ i ∈ unitSet D.st D.n u, (if D.ord i then D.J i else 0) ≤ (1 / cl + 1) * Jmax := by
    intro u hu
    have hu' : u < D.nU := by have := (mem_Ico.1 hu).2; omega
    rw [← sum_filter]
    calc ∑ i ∈ (unitSet D.st D.n u).filter D.ord, D.J i
        ≤ ∑ i ∈ (unitSet D.st D.n u).filter D.ord, Jmax :=
          sum_le_sum fun i hi => (hord i (mem_filter.1 hi).2).2
      _ = (((unitSet D.st D.n u).filter D.ord).card : ℝ) * Jmax := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (1 / cl + 1) * Jmax :=
          mul_le_mul_of_nonneg_right
            (D.unit_ord_card_le maj hst hJ hcl (fun i h => (hord i h).1) hu') hJm
  calc ∑ u ∈ Ico (j - K) j, ∑ i ∈ unitSet D.st D.n u, (if D.ord i then D.J i else 0)
      ≤ ∑ u ∈ Ico (j - K) j, (1 / cl + 1) * Jmax := sum_le_sum hunit
    _ = K * ((1 / cl + 1) * Jmax) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        congr 1
        rw [show j - (j - K) = K by omega]

end PathData

/-! ## The selection depends only on the prefix up to the good position -/

theorem stAcc_congr {J J' : ℕ → ℝ} {maj maj' : ℕ → Prop} (i : ℕ)
    (hJ : ∀ k ≤ i, J k = J' k) (hm : ∀ k ≤ i, maj k ↔ maj' k) :
    stAcc J maj i = stAcc J' maj' i := by
  induction i with
  | zero => simp [stAcc, hJ 0 le_rfl]
  | succ i ih =>
    have e := ih (fun k hk => hJ k (by omega)) (fun k hk => hm k (by omega))
    simp only [stAcc, e, hm i (by omega), hm (i + 1) le_rfl, hJ (i + 1) le_rfl]

theorem isStart_congr {J J' : ℕ → ℝ} {maj maj' : ℕ → Prop} (i : ℕ)
    (hJ : ∀ k < i, J k = J' k) (hm : ∀ k ≤ i, maj k ↔ maj' k) :
    IsStart J maj i ↔ IsStart J' maj' i := by
  cases i with
  | zero => exact ⟨fun _ => isStart_zero _ _, fun _ => isStart_zero _ _⟩
  | succ i =>
    rw [isStart_succ, isStart_succ]
    unfold acc
    rw [stAcc_congr i (fun k hk => hJ k (by omega)) (fun k hk => hm k (by omega)),
      hm i (by omega), hm (i + 1) le_rfl]

namespace PathData

theorem U_congr {D D' : PathData} {p : ℕ} (hst : ∀ i ≤ p, D.st i ↔ D'.st i) {i : ℕ} (hi : i ≤ p) :
    U D.st i = U D'.st i := by
  unfold U cnt
  rw [filter_congr fun k hk => hst k (by have := mem_range.1 hk; omega)]

/-- **The selection is decided at the good position.**  If two paths agree on the unit starts and
good positions up to `p` and on the information and ordinary positions before `p`, and `p` is a
good position of the first, then the segment ending before the unit of `p` is selected on one
path iff it is selected on the other. -/
theorem sel_congr (D D' : PathData) (p : ℕ) (hpn : p < D.n) (hpn' : p < D'.n)
    (hst : ∀ i ≤ p, D.st i ↔ D'.st i) (hJ : ∀ i < p, D.J i = D'.J i)
    (hord : ∀ i < p, D.ord i ↔ D'.ord i) (hgood : ∀ i ≤ p, D.good i ↔ D'.good i)
    (h0 : D.st 0) (hgp : D.good p) (K Q B : ℕ) (g1 e e' : ℝ) :
    D.Sel K Q B g1 e e' (U D.st p) ↔ D'.Sel K Q B g1 e e' (U D.st p) := by
  set j := U D.st p with hj
  have h0' : D'.st 0 := (hst 0 (Nat.zero_le _)).1 h0
  have hUp : U D'.st p = j := (U_congr hst le_rfl).symm
  have hUi : ∀ i < p, U D.st i = U D'.st i := fun i hi => U_congr hst hi.le
  have hlt : ∀ i, U D.st i < j → i < p := by
    intro i h; by_contra hc; push_neg at hc; have := U_mono D.st hc; omega
  have hlt' : ∀ i, U D'.st i < j → i < p := by
    intro i h; by_contra hc; push_neg at hc; have := U_mono D'.st hc; omega
  have hGU : ∀ u < j, D.GU u ↔ D'.GU u := by
    intro u hu
    constructor
    · rintro ⟨i, hi, hUu, hg⟩
      have hip : i < p := hlt i (by omega)
      exact ⟨i, by omega, by rw [← hUi i hip]; exact hUu, (hgood i hip.le).1 hg⟩
    · rintro ⟨i, hi, hUu, hg⟩
      have hip : i < p := hlt' i (by omega)
      exact ⟨i, by omega, by rw [hUi i hip]; exact hUu, (hgood i hip.le).2 hg⟩
  have hGUj : D.GU j := ⟨p, hpn, rfl, hgp⟩
  have hGUj' : D'.GU j := ⟨p, hpn', hUp, (hgood p le_rfl).1 hgp⟩
  have hseg : ∀ i, (i < D.n ∧ D.InSeg K j i) ↔ (i < D'.n ∧ D'.InSeg K j i) := by
    intro i
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hip := hlt i h2
      exact ⟨by omega, by rw [← hUi i hip]; exact h2, by rw [← hUi i hip]; exact h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hip := hlt' i h2
      exact ⟨by omega, by rw [hUi i hip]; exact h2, by rw [hUi i hip]; exact h3⟩
  have hwin : (Ico (j - K) j).filter D.GU = (Ico (j - K) j).filter D'.GU :=
    filter_congr fun u hu => hGU u (mem_Ico.1 hu).2
  have hfar : D.farSet K Q j = D'.farSet K Q j := by
    unfold farSet
    refine filter_congr fun u _ => ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun v hv hg => h2 v hv ((hGU v (by have := (mem_Icc.1 hv).2; omega)).2 hg)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun v hv hg => h2 v hv ((hGU v (by have := (mem_Icc.1 hv).2; omega)).1 hg)⟩
  have hnon : D.nonOrdInfo K j = D'.nonOrdInfo K j := by
    have key : ∀ D'' : PathData, p < D''.n → (∀ i, D''.InSeg K j i → i < p) →
        D''.nonOrdInfo K j = ∑ i ∈ range p, if D''.InSeg K j i ∧ ¬ D''.ord i then D''.J i else 0 := by
      intro D'' hp'' hl''
      unfold nonOrdInfo
      symm
      apply sum_subset (range_subset_range.2 hp''.le)
      intro i hi hip
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hip (mem_range.2 (hl'' i h1))
    rw [key D hpn (fun i h => hlt i h.1), key D' hpn' (fun i h => hlt' i h.1)]
    refine sum_congr rfl fun i hi => ?_
    have hip := mem_range.1 hi
    have e1 : D.InSeg K j i ↔ D'.InSeg K j i := by
      unfold InSeg; rw [hUi i hip]
    rw [propext e1, propext (hord i hip), hJ i hip]
  have hc4 : D.Cond_eq4_4 K B e j ↔ D'.Cond_eq4_4 K B e j := by
    have hsum : ∀ F : Finset ℕ, (∀ t ∈ F, ∀ i ∈ Ico t (t + B), i < D.n ∧ D.InSeg K j i) →
        ∑ t ∈ F, ∑ i ∈ (Ico t (t + B)).filter D.ord, D.J i =
          ∑ t ∈ F, ∑ i ∈ (Ico t (t + B)).filter D'.ord, D'.J i := by
      intro F hF
      refine sum_congr rfl fun t ht => ?_
      have hp' : ∀ i ∈ Ico t (t + B), i < p := fun i hi => hlt i (hF t ht i hi).2.1
      rw [filter_congr fun i hi => hord i (hp' i hi)]
      exact sum_congr rfl fun i hi => hJ i (hp' i (mem_filter.1 hi).1)
    unfold Cond_eq4_4
    constructor
    · intro h F hF hd
      have hF0 : ∀ t ∈ F, ∀ i ∈ Ico t (t + B), i < D.n ∧ D.InSeg K j i :=
        fun t ht i hi => (hseg i).2 (hF t ht i hi)
      rw [← hsum F hF0]; exact h F hF0 hd
    · intro h F hF hd
      have hF0 : ∀ t ∈ F, ∀ i ∈ Ico t (t + B), i < D'.n ∧ D'.InSeg K j i :=
        fun t ht i hi => (hseg i).1 (hF t ht i hi)
      rw [hsum F hF]; exact h F hF0 hd
  unfold Sel
  rw [hwin, hfar, hnon, propext hc4]
  constructor
  · rintro ⟨h1, -, -, h4, h5, h6, h7⟩
    exact ⟨h1, D'.GU_lt h0' hGUj', hGUj', h4, h5, h6, h7⟩
  · rintro ⟨h1, -, -, h4, h5, h6, h7⟩
    exact ⟨h1, D.GU_lt h0 hGUj, hGUj, h4, h5, h6, h7⟩

end PathData

namespace FlagTree

variable {Ω : Type*} [Fintype Ω] (T : FlagTree Ω) {β : Type*} (P : Ω → β)

/-- **The selection is decided by `P` and the slope prefix at the good position.**  If `ω'` has
the same point as `ω` and the same level-`p` slope cell, where `p < τ ω` is a good position of
`ω`, then the segment ending before the unit of `p` is selected for `ω'` iff for `ω`. -/
theorem sel_congr (τ : Ω → ℕ) (hτ : T.IsStop τ) (lam0 lam : ℝ) (good : ℕ → Ω → Prop)
    (hgoodc : ∀ i ω ω', ω' ∈ T.cellP P i ω → (good i ω' ↔ good i ω))
    {p : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P p ω) (hp : p < τ ω) (hgp : good p ω)
    (K Q B : ℕ) (g1 e e' : ℝ) :
    (T.pathOf τ lam0 lam good ω).Sel K Q B g1 e e' (U (T.pathOf τ lam0 lam good ω).st p) ↔
      (T.pathOf τ lam0 lam good ω').Sel K Q B g1 e e' (U (T.pathOf τ lam0 lam good ω).st p) := by
  have hk : ∀ i ≤ p, T.key i ω' = T.key i ω :=
    fun i hi => T.key_eq_of_le hi ((T.mem_cellP P).1 h).2
  have hJ : ∀ i < p, T.J i ω = T.J i ω' := fun i hi => (T.J_congr (hk (i + 1) (by omega))).symm
  have hmaj : ∀ i ≤ p, lam0 ≤ T.sb i ω ↔ lam0 ≤ T.sb i ω' := by
    intro i hi; rw [T.sb_congr (hk i hi)]
  apply PathData.sel_congr _ _ p hp ((hτ p ω ω' (hk p le_rfl)).2 hp)
  · intro i hi
    exact isStart_congr i (fun k hk' => hJ k (by omega)) (fun k hk' => hmaj k (by omega))
  · exact hJ
  · intro i hi; show lam ≤ T.sb i ω ↔ lam ≤ T.sb i ω'; rw [T.sb_congr (hk i hi.le)]
  · intro i hi
    exact (hgoodc i ω ω' (T.cellP_mono P hi ω h)).symm
  · exact isStart_zero _ _
  · exact hgp

/-- **Unit boundaries are read off the slope prefix.**  If `ω'` and `ω` have the same level-`p`
slope cell, their unit starts at positions `≤ p` coincide, hence so do the unit indices of
positions `≤ p`.  (Positions `i < τ` are also determined at level `i`, by `IsStop`.) -/
theorem U_congr (τ : Ω → ℕ) (lam0 lam : ℝ) (good : ℕ → Ω → Prop) {p : ℕ} {ω ω' : Ω}
    (h : T.key p ω' = T.key p ω) {i : ℕ} (hi : i ≤ p) :
    U (T.pathOf τ lam0 lam good ω).st i = U (T.pathOf τ lam0 lam good ω').st i := by
  have hk : ∀ i ≤ p, T.key i ω' = T.key i ω := fun i hi => T.key_eq_of_le hi h
  apply PathData.U_congr (p := p) _ hi
  intro k hk'
  exact isStart_congr k (fun m hm => (T.J_congr (hk (m + 1) (by omega))).symm)
    (fun m hm => by show lam0 ≤ T.sb m ω ↔ lam0 ≤ T.sb m ω'; rw [T.sb_congr (hk m (by omega))])

/-- Tree form of the segment information bound: a segment of `K` units ending before a unit
carries actual information at least `⌊K/2⌋ · min 1 (-log(1-λ₀))`. -/
theorem seg_info_ge (τ : Ω → ℕ) (lam0 lam : ℝ) (good : ℕ → Ω → Prop) (ω : Ω) (K j : ℕ)
    (hKj : K ≤ j) (hj : j ≤ (T.pathOf τ lam0 lam good ω).nU) :
    ((K / 2 : ℕ) : ℝ) * min 1 (-logb 2 (1 - lam0)) ≤
      ∑ i ∈ (range (τ ω)).filter ((T.pathOf τ lam0 lam good ω).InSeg K j), T.J i ω :=
  (T.pathOf τ lam0 lam good ω).seg_info_ge (fun i => lam0 ≤ T.sb i ω) rfl
    (fun i => T.infoP_nonneg triv i ω) (fun i h => T.J_ge_of_sb h) K j hKj hj

/-- Tree form of the bound on the number of units. -/
theorem nU_le (τ : Ω → ℕ) (Θ : ℝ) (hΘ : 0 < Θ)
    (hthr : ∀ ω i, i < τ ω → (2 : ℝ) ^ (-Θ) < T.cm i ω)
    (lam0 lam : ℝ) (hlam0 : 0 < lam0) (hlam0' : lam0 < 1) (good : ℕ → Ω → Prop) (ω : Ω) :
    ((T.pathOf τ lam0 lam good ω).nU : ℝ) ≤ 2 * Θ / min 1 (-logb 2 (1 - lam0)) + 2 := by
  apply (T.pathOf τ lam0 lam good ω).nU_le (fun i => lam0 ≤ T.sb i ω) rfl
    (fun i => T.infoP_nonneg triv i ω) (neg_logb_one_sub_pos hlam0 hlam0')
    (fun i h => T.J_ge_of_sb h)
  show ∑ i ∈ range (τ ω - 1), T.infoP triv i ω < Θ
  rcases Nat.eq_zero_or_pos (τ ω) with h0 | hpos
  · rw [h0]; simpa using hΘ
  · rw [T.sum_infoP triv]
    have h1 := hthr ω (τ ω - 1) (by omega)
    have h2 := logb_lt_logb one_lt_two (by positivity) h1
    rw [logb_rpow two_pos (by norm_num)] at h2
    have h0 : T.cmP triv 0 ω = 1 := T.cm_zero ω
    rw [h0, logb_one]
    change -Θ < logb 2 (T.cmP triv (τ ω - 1) ω) at h2
    linarith

/-- Tree form of the bound on the ordinary information of a segment of `K` units:
at most `K (1/c_λ + 1) log(1/λ)` with `c_λ = -log(1-λ)`. -/
theorem seg_ord_info_le (τ : Ω → ℕ) (lam0 lam : ℝ) (hlam : 0 < lam) (hlam' : lam < 1)
    (good : ℕ → Ω → Prop) (ω : Ω) (K j : ℕ) (hKj : K ≤ j)
    (hj : j ≤ (T.pathOf τ lam0 lam good ω).nU) :
    ∑ i ∈ (range (τ ω)).filter ((T.pathOf τ lam0 lam good ω).InSeg K j),
        (if lam ≤ T.sb i ω then T.J i ω else 0) ≤
      K * ((1 / (-logb 2 (1 - lam)) + 1) * (-logb 2 lam)) := by
  have hJm : 0 ≤ -logb 2 lam := by
    have := logb_nonpos (b := 2) one_lt_two hlam.le (by linarith); linarith
  exact (T.pathOf τ lam0 lam good ω).seg_ord_info_le (fun i => lam0 ≤ T.sb i ω) rfl
    (fun i => T.infoP_nonneg triv i ω) (neg_logb_one_sub_pos hlam hlam') hJm
    (fun i h => ⟨T.J_ge_of_sb h, T.J_le_of_sb h hlam⟩) K j hKj hj

end FlagTree

end

end Halving.Segments
