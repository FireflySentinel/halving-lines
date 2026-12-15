import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# §4.3: time units and segments along one path (pathwise combinatorics)

Everything in this file concerns a single path: its length `n` (the stopping level `τ`), the
actual information `J i` of position `i`, the major / ordinary / good predicates on positions.

* `stAcc` builds the time units greedily: a major position is a unit by itself; otherwise a unit
  is continued until its accumulated information reaches one bit or the next position is major.
* For any start predicate `st` with `st 0`, `U st i` is the index of the unit containing position
  `i` and `cnt st n` the number of units.
* For a path (`PathData`) and parameters `K Q B g1 e e'` we define the selection `Sel j` of the
  complete segment of units `[j-K, j)` followed by the good unit `j` (the requirements of Proposition 4.5 and its proof),
  and prove the pathwise counting inequality `card_good_le` that underlies the expectation bound.
-/

namespace Halving.Segments

open Finset Real
open scoped Classical

noncomputable section

/-! ## Greedy unit starts -/

/-- Unit starts (first component) and the information accumulated in the current unit up to and
including the position (second component). -/
def stAcc (J : ℕ → ℝ) (maj : ℕ → Prop) : ℕ → Bool × ℝ
  | 0 => (true, J 0)
  | i + 1 =>
    if maj i ∨ maj (i + 1) ∨ 1 ≤ (stAcc J maj i).2 then (true, J (i + 1))
    else (false, (stAcc J maj i).2 + J (i + 1))

/-- Position `i` starts a unit. -/
def IsStart (J : ℕ → ℝ) (maj : ℕ → Prop) (i : ℕ) : Prop := (stAcc J maj i).1 = true

/-- Information accumulated in the unit of `i` up to `i`. -/
def acc (J : ℕ → ℝ) (maj : ℕ → Prop) (i : ℕ) : ℝ := (stAcc J maj i).2

section Greedy

variable (J : ℕ → ℝ) (maj : ℕ → Prop)

theorem isStart_zero : IsStart J maj 0 := rfl

theorem acc_zero : acc J maj 0 = J 0 := rfl

theorem isStart_succ (i : ℕ) :
    IsStart J maj (i + 1) ↔ maj i ∨ maj (i + 1) ∨ 1 ≤ acc J maj i := by
  unfold IsStart acc
  simp only [stAcc]
  split_ifs with h <;> simp [h]

theorem acc_succ (i : ℕ) :
    acc J maj (i + 1) = (if IsStart J maj (i + 1) then 0 else acc J maj i) + J (i + 1) := by
  have := isStart_succ J maj i
  unfold IsStart acc at *
  simp only [stAcc] at *
  split_ifs with h1 h2 h2 <;> simp_all

theorem isStart_of_maj {i : ℕ} (h : maj i) : IsStart J maj i := by
  cases i with
  | zero => exact isStart_zero J maj
  | succ i => exact (isStart_succ J maj i).2 (Or.inr (Or.inl h))

theorem isStart_succ_of_maj {i : ℕ} (h : maj i) : IsStart J maj (i + 1) :=
  (isStart_succ J maj i).2 (Or.inl h)

end Greedy

/-! ## Unit indices for an arbitrary start predicate -/

section Count

variable (st : ℕ → Prop)

/-- Number of unit starts strictly before position `i`. -/
def cnt (i : ℕ) : ℕ := ((range i).filter st).card

/-- Index of the unit containing position `i`. -/
def U (i : ℕ) : ℕ := cnt st (i + 1) - 1

theorem cnt_succ (i : ℕ) : cnt st (i + 1) = cnt st i + if st i then 1 else 0 := by
  unfold cnt
  rw [card_filter, card_filter, sum_range_succ]

theorem cnt_mono {i j : ℕ} (h : i ≤ j) : cnt st i ≤ cnt st j :=
  card_le_card (filter_subset_filter _ (range_subset_range.2 h))

theorem cnt_pos (h0 : st 0) (i : ℕ) : 0 < cnt st (i + 1) := by
  have h2 := cnt_mono st (show 0 + 1 ≤ i + 1 by omega)
  have h1 : cnt st (0 + 1) = 1 := by rw [cnt_succ]; simp [cnt, h0]
  omega

theorem U_mono {i j : ℕ} (h : i ≤ j) : U st i ≤ U st j := by
  unfold U; have := cnt_mono st (show i + 1 ≤ j + 1 by omega); omega

theorem U_lt (h0 : st 0) {i n : ℕ} (h : i < n) : U st i < cnt st n := by
  unfold U
  have h1 := cnt_mono st (show i + 1 ≤ n by omega)
  have h2 := cnt_pos st h0 i
  omega

theorem U_lt_of_start (h0 : st 0) {i j : ℕ} (hij : i < j) (hj : st j) : U st i < U st j := by
  unfold U
  have h1 := cnt_mono st (show i + 1 ≤ j by omega)
  have h2 := cnt_succ st j
  have h3 := cnt_pos st h0 i
  rw [if_pos hj] at h2
  omega

end Count

/-! ## Elementary counting -/

/-- Markov-type counting. -/
theorem card_lt_mul_le_sum (s : Finset ℕ) (X : ℕ → ℝ) (hX : ∀ j ∈ s, 0 ≤ X j) (c : ℝ)
    (hc : 0 ≤ c) : ((s.filter fun j => c < X j).card : ℝ) * c ≤ ∑ j ∈ s, X j := by
  calc ((s.filter fun j => c < X j).card : ℝ) * c = ∑ j ∈ s.filter (fun j => c < X j), c := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ s.filter (fun j => c < X j), X j := sum_le_sum fun j hj => (mem_filter.1 hj).2.le
    _ ≤ ∑ j ∈ s, X j := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun j hj _ => hX j hj

/-- Each position lies in at most `K` segments `[j-K, j)` of units. -/
theorem sum_seg_le (nU n K : ℕ) (Uf : ℕ → ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ j ∈ range nU, ∑ i ∈ range n, (if Uf i < j ∧ j ≤ Uf i + K then f i else 0) ≤
      K * ∑ i ∈ range n, f i := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf i)
  have : ((range nU).filter fun j => Uf i < j ∧ j ≤ Uf i + K) ⊆ Ioc (Uf i) (Uf i + K) := by
    intro j hj; rw [mem_filter] at hj; rw [mem_Ioc]; exact hj.2
  have h2 := card_le_card this
  rw [Nat.card_Ioc] at h2
  exact_mod_cast (show _ ≤ K by omega)

/-- The good-position requirement of Proposition 4.5 (count of good units in the look-back window): ends in `G` whose window
`[j-K, j)` holds fewer than `g1 K` elements of `G` are at most `(g1 K + 1)(N/K + 1)`. -/
theorem card_few_good_le (G : Finset ℕ) (K N : ℕ) (hK : 0 < K) (g1 : ℝ) (hg1 : 0 ≤ g1)
    (hG : ∀ j ∈ G, j < N) :
    ((G.filter fun j => (((Ico (j - K) j).filter (· ∈ G)).card : ℝ) < g1 * K).card : ℝ) ≤
      (g1 * K + 1) * ((N : ℝ) / K + 1) := by
  set Bad := G.filter fun j => (((Ico (j - K) j).filter (· ∈ G)).card : ℝ) < g1 * K with hBad
  have hmaps : ∀ j ∈ Bad, j / K ∈ range (N / K + 1) := by
    intro j hj
    rw [mem_range]
    have := hG j (mem_filter.1 hj).1
    have := Nat.div_le_div_right (c := K) this.le
    omega
  rw [card_eq_sum_card_fiberwise hmaps]
  have hblock : ∀ b ∈ range (N / K + 1),
      ((Bad.filter fun j => j / K = b).card : ℝ) ≤ g1 * K + 1 := by
    intro b _
    set Fb := Bad.filter fun j => j / K = b
    rcases Fb.eq_empty_or_nonempty with he | hne
    · rw [he]; simp; positivity
    · set jm := Fb.max' hne
      have hjm : jm ∈ Fb := Fb.max'_mem hne
      have hjmB : jm ∈ Bad := (mem_filter.1 hjm).1
      have hsub : Fb.erase jm ⊆ (Ico (jm - K) jm).filter (· ∈ G) := by
        intro j hj
        rw [mem_erase] at hj
        have hjF := hj.2
        have hle : j ≤ jm := Fb.le_max' j hjF
        have hb1 : j / K = b := (mem_filter.1 hjF).2
        have hb2 : jm / K = b := (mem_filter.1 hjm).2
        have e1 := Nat.div_mul_le_self j K
        have e2 := Nat.lt_div_mul_add (a := jm) hK
        rw [hb1] at e1
        rw [hb2] at e2
        rw [mem_filter, mem_Ico]
        refine ⟨⟨by omega, by omega⟩, (mem_filter.1 (mem_filter.1 hjF).1).1⟩
      have h1 := card_le_card hsub
      have h2 : (((Ico (jm - K) jm).filter (· ∈ G)).card : ℝ) < g1 * K := (mem_filter.1 hjmB).2
      have h3 := card_erase_of_mem hjm
      have h4 : 0 < Fb.card := card_pos.2 hne
      have h5 : (Fb.card : ℝ) = ((Fb.erase jm).card : ℝ) + 1 := by
        rw [h3]; push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h4.ne')]; ring
      have h6 : ((Fb.erase jm).card : ℝ) ≤ (((Ico (jm - K) jm).filter (· ∈ G)).card : ℝ) := by
        exact_mod_cast h1
      linarith
  push_cast
  calc ∑ b ∈ range (N / K + 1), ((Bad.filter fun j => j / K = b).card : ℝ)
      ≤ ∑ b ∈ range (N / K + 1), (g1 * K + 1) := sum_le_sum hblock
    _ = ((N / K : ℕ) + 1 : ℝ) * (g1 * K + 1) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((N : ℝ) / K + 1) * (g1 * K + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := Nat.cast_div_le (α := ℝ) (m := N) (n := K)
        linarith
    _ = (g1 * K + 1) * ((N : ℝ) / K + 1) := by ring

/-! ## Excess of ordinary information -/

section Excess

variable (J : ℕ → ℝ) (ord : ℕ → Prop)

/-- Number of ordinary positions in `[k, m)`. -/
def ordCnt (k m : ℕ) : ℕ := ((Ico k m).filter ord).card

/-- Ordinary information in `[k, m)`. -/
def ordSum (k m : ℕ) : ℝ := ∑ i ∈ (Ico k m).filter ord, J i

/-- The excess at a start `k`: the largest amount by which the ordinary information of the first
at most `B` ordinary positions from `k` (before `n`) exceeds `c`. -/
def exc (n B : ℕ) (c : ℝ) (k : ℕ) : ℝ :=
  (((Icc k n).filter fun m => ordCnt ord k m ≤ B).sup fun m => (ordSum J ord k m - c).toNNReal
    : NNReal)

theorem exc_nonneg (n B : ℕ) (c : ℝ) (k : ℕ) : 0 ≤ exc J ord n B c k := NNReal.coe_nonneg _

theorem le_exc {n B : ℕ} {c : ℝ} {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n) (hB : ordCnt ord k m ≤ B) :
    ordSum J ord k m - c ≤ exc J ord n B c k := by
  unfold exc
  have hmem : m ∈ (Icc k n).filter fun m => ordCnt ord k m ≤ B :=
    mem_filter.2 ⟨mem_Icc.2 ⟨hkm, hm⟩, hB⟩
  have := le_sup (f := fun m => (ordSum J ord k m - c).toNNReal) hmem
  calc ordSum J ord k m - c ≤ ((ordSum J ord k m - c).toNNReal : ℝ) := Real.le_coe_toNNReal _
    _ ≤ _ := by exact_mod_cast this

theorem exists_of_lt_exc {n B : ℕ} {c : ℝ} {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (h : t < exc J ord n B c k) :
    ∃ m, k ≤ m ∧ m ≤ n ∧ ordCnt ord k m ≤ B ∧ t < ordSum J ord k m - c := by
  unfold exc at h
  have h' : t.toNNReal < ((Icc k n).filter fun m => ordCnt ord k m ≤ B).sup
      fun m => (ordSum J ord k m - c).toNNReal := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht]; exact h
  obtain ⟨m, hm, hlt⟩ := (Finset.lt_sup_iff).1 h'
  rw [mem_filter, mem_Icc] at hm
  refine ⟨m, hm.1.1, hm.1.2, hm.2, ?_⟩
  rw [Real.toNNReal_lt_toNNReal_iff'] at hlt
  exact hlt.1

/-- On an interval of `B` consecutive positions below `n`, the ordinary information is at most
`c` plus the excesses of the ordinary positions in the interval. -/
theorem interval_le (n B : ℕ) (c : ℝ) (hc : 0 ≤ c) (t : ℕ) (ht : t + B ≤ n) :
    ∑ i ∈ (Ico t (t + B)).filter ord, J i ≤
      c + ∑ k ∈ (Ico t (t + B)).filter ord, exc J ord n B c k := by
  have hnn : 0 ≤ ∑ k ∈ (Ico t (t + B)).filter ord, exc J ord n B c k :=
    sum_nonneg fun k _ => exc_nonneg J ord n B c k
  set S := (Ico t (t + B)).filter ord with hS
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he]; simp; exact hc
  · set k0 := S.min' hne
    have hk0 : k0 ∈ S := S.min'_mem hne
    have hk0' := mem_filter.1 hk0
    have hk0I := mem_Ico.1 hk0'.1
    -- the ordinary positions of the interval are those of `[k0, t+B)`
    have hSeq : S = (Ico k0 (t + B)).filter ord := by
      ext i
      simp only [hS, mem_filter, mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨S.min'_le i (by rw [hS, mem_filter, mem_Ico]; exact ⟨⟨h1, h2⟩, h3⟩), h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨by omega, h2⟩, h3⟩
    have hcnt : ordCnt ord k0 (t + B) ≤ B := by
      unfold ordCnt
      have := card_le_card (filter_subset ord (Ico k0 (t + B)))
      rw [Nat.card_Ico] at this
      omega
    have h1 := le_exc J ord (n := n) (c := c) hk0I.2.le ht hcnt
    have h2 : exc J ord n B c k0 ≤ ∑ k ∈ S, exc J ord n B c k :=
      single_le_sum (fun k _ => exc_nonneg J ord n B c k) hk0
    unfold ordSum at h1
    rw [← hSeq] at h1
    linarith

end Excess

/-! ## Segments and the selection along one path -/

/-- The data of one path. -/
structure PathData where
  /-- number of positions (the stopping level) -/
  n : ℕ
  /-- unit starts -/
  st : ℕ → Prop
  /-- actual information of a position -/
  J : ℕ → ℝ
  /-- ordinary positions -/
  ord : ℕ → Prop
  /-- good positions -/
  good : ℕ → Prop

namespace PathData

variable (D : PathData)

/-- Number of units. -/
def nU : ℕ := cnt D.st D.n

/-- Unit `u` contains a good position. -/
def GU (u : ℕ) : Prop := ∃ i < D.n, U D.st i = u ∧ D.good i

/-- Position `i` lies in the segment of units `[j-K, j)`. -/
def InSeg (K j i : ℕ) : Prop := U D.st i < j ∧ j ≤ U D.st i + K

/-- No good unit in `[u, u+R]`. -/
def NoGood (R u : ℕ) : Prop := ∀ v ∈ Icc u (u + R), ¬ D.GU v

/-- Number of `u < M` with no good unit in `[u, u+Q]` but some good unit in `[u, u+K]`. -/
def gapCount (M Q K : ℕ) : ℕ := ((range M).filter fun u => D.NoGood Q u ∧ ¬ D.NoGood K u).card

/-- Non-ordinary information in the segment ending before unit `j`. -/
def nonOrdInfo (K j : ℕ) : ℝ :=
  ∑ i ∈ range D.n, if D.InSeg K j i ∧ ¬ D.ord i then D.J i else 0

/-- Units of the segment from which the next good unit is more than `Q` units away (checked
only at distance more than `Q` from the end). -/
def farSet (K Q j : ℕ) : Finset ℕ :=
  (Ico (j - K) j).filter fun u => u + Q < j ∧ D.NoGood Q u

/-- Inequality (4.4): every family of pairwise disjoint intervals of `B`
consecutive positions inside the segment carries ordinary information at most
`#family · (B + 4 log B) + e K`. -/
def Cond_eq4_4 (K B : ℕ) (e : ℝ) (j : ℕ) : Prop :=
  ∀ F : Finset ℕ, (∀ t ∈ F, ∀ i ∈ Ico t (t + B), i < D.n ∧ D.InSeg K j i) →
    (∀ t ∈ F, ∀ t' ∈ F, t < t' → t + B ≤ t') →
    ∑ t ∈ F, ∑ i ∈ (Ico t (t + B)).filter D.ord, D.J i ≤
      F.card * ((B : ℝ) + 4 * logb 2 B) + e * K

/-- Selection of the complete segment of units `[j-K, j)`, followed by unit `j`
(the requirements of Proposition 4.5 and its proof). -/
def Sel (K Q B : ℕ) (g1 e e' : ℝ) (j : ℕ) : Prop :=
  K ≤ j ∧ j < D.nU ∧ D.GU j ∧
  g1 * K ≤ (((Ico (j - K) j).filter D.GU).card : ℝ) ∧
  D.nonOrdInfo K j ≤ e * K ∧
  ((D.farSet K Q j).card : ℝ) ≤ e' * K ∧
  D.Cond_eq4_4 K B e j

theorem GU_lt (h0 : D.st 0) {u : ℕ} (h : D.GU u) : u < D.nU := by
  obtain ⟨i, hi, rfl, -⟩ := h
  exact U_lt D.st h0 hi

/-- The bound on the non-ordinary information (proof of Proposition 4.5) fails for few segments. -/
theorem card_nonOrd_le (K : ℕ) (e : ℝ) (he : 0 < e) (hK : 0 < K) (hJ : ∀ i, 0 ≤ D.J i) :
    (((range D.nU).filter fun j => e * K < D.nonOrdInfo K j).card : ℝ) ≤
      (∑ i ∈ range D.n, if ¬ D.ord i then D.J i else 0) / e := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := card_lt_mul_le_sum (range D.nU) (D.nonOrdInfo K)
    (fun j _ => sum_nonneg fun i _ => by split_ifs <;> simp [hJ]) (e * K) (by positivity)
  have h2 := sum_seg_le D.nU D.n K (U D.st) (fun i => if ¬ D.ord i then D.J i else 0)
    (fun i => by split_ifs <;> simp [hJ])
  have e3 : ∑ j ∈ range D.nU, D.nonOrdInfo K j = ∑ j ∈ range D.nU, ∑ i ∈ range D.n,
      (if U D.st i < j ∧ j ≤ U D.st i + K then (if ¬ D.ord i then D.J i else 0) else 0) := by
    refine sum_congr rfl fun j _ => ?_
    unfold nonOrdInfo
    refine sum_congr rfl fun i _ => ?_
    unfold InSeg
    by_cases h1 : U D.st i < j ∧ j ≤ U D.st i + K <;> by_cases h2 : D.ord i <;> simp [h1, h2]
  rw [← e3] at h2
  rw [le_div_iff₀ he]
  have h4 : ((range D.nU).filter fun j => e * K < D.nonOrdInfo K j).card * e * K ≤
      (∑ i ∈ range D.n, if ¬ D.ord i then D.J i else 0) * K := by nlinarith
  exact le_of_mul_le_mul_right h4 hK'

/-- The look-ahead requirement (proof of Proposition 4.5) fails for few segments ending at a good
unit. -/
theorem card_far_le (h0 : D.st 0) (K Q M : ℕ) (hQK : Q ≤ K) (hM : D.nU ≤ M) (e' : ℝ)
    (he' : 0 < e') (hK : 0 < K) :
    (((range D.nU).filter fun j => D.GU j ∧ e' * K < (D.farSet K Q j).card).card : ℝ) ≤
      (D.gapCount M Q K : ℝ) / e' := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set X : ℕ → ℝ := fun j => if D.GU j then ((D.farSet K Q j).card : ℝ) else 0 with hX
  have h1 := card_lt_mul_le_sum (range D.nU) X (fun j _ => by
    simp only [hX]; split_ifs <;> positivity) (e' * K) (by positivity)
  have hfil : ((range D.nU).filter fun j => D.GU j ∧ e' * K < (D.farSet K Q j).card) =
      (range D.nU).filter fun j => e' * K < X j := by
    ext j; simp only [mem_filter, hX]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by rw [if_pos h2]; exact h3⟩
    · rintro ⟨h1, h2⟩
      by_cases hg : D.GU j
      · rw [if_pos hg] at h2; exact ⟨h1, hg, h2⟩
      · rw [if_neg hg] at h2; exfalso; have : (0 : ℝ) ≤ e' * K := by positivity
        linarith
  -- double counting of the pairs (j, u)
  have h2 : ∑ j ∈ range D.nU, X j ≤ K * (D.gapCount D.nU Q K : ℝ) := by
    have e1 : ∀ j ∈ range D.nU, X j = ∑ u ∈ range D.nU,
        (if D.GU j ∧ j - K ≤ u ∧ u < j ∧ u + Q < j ∧ D.NoGood Q u then (1 : ℝ) else 0) := by
      intro j hj
      simp only [hX]
      by_cases hg : D.GU j
      · rw [if_pos hg, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 1
        unfold farSet
        congr 1
        ext u; simp only [mem_filter, mem_Ico, mem_range]
        have := mem_range.1 hj
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨by omega, hg, h1, h2, h3, h4⟩
        · rintro ⟨-, -, h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
      · rw [if_neg hg]; symm; apply sum_eq_zero; intro u _; rw [if_neg]; tauto
    rw [sum_congr rfl e1, sum_comm]
    have eg : (D.gapCount D.nU Q K : ℝ) = ∑ u ∈ range D.nU,
        (if D.NoGood Q u ∧ ¬ D.NoGood K u then (1 : ℝ) else 0) := by
      unfold gapCount; rw [sum_boole]
    rw [eg, mul_sum]
    refine sum_le_sum fun u _ => ?_
    by_cases hq : D.NoGood Q u ∧ ¬ D.NoGood K u
    · rw [if_pos hq, mul_one]
      calc ∑ j ∈ range D.nU,
            (if D.GU j ∧ j - K ≤ u ∧ u < j ∧ u + Q < j ∧ D.NoGood Q u then (1 : ℝ) else 0)
          ≤ ∑ j ∈ range D.nU, (if u < j ∧ j ≤ u + K then (1 : ℝ) else 0) := by
            apply sum_le_sum; intro j _
            by_cases h1 : D.GU j ∧ j - K ≤ u ∧ u < j ∧ u + Q < j ∧ D.NoGood Q u
            · have h2 : u < j ∧ j ≤ u + K := ⟨h1.2.2.1, by have := h1.2.1; omega⟩
              rw [if_pos h1, if_pos h2]
            · rw [if_neg h1]; split_ifs <;> norm_num
        _ ≤ K := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
            have : ((range D.nU).filter fun j => u < j ∧ j ≤ u + K) ⊆ Ioc u (u + K) := by
              intro j hj; rw [mem_filter] at hj; rw [mem_Ioc]; exact hj.2
            have h2 := card_le_card this
            rw [Nat.card_Ioc] at h2
            exact_mod_cast (show _ ≤ K by omega)
    · rw [if_neg hq, mul_zero]
      apply le_of_eq; apply sum_eq_zero; intro j _
      rw [if_neg]
      rintro ⟨hg, h1, h2, h3, h4⟩
      apply hq
      refine ⟨h4, fun hK => hK j (mem_Icc.2 ⟨h2.le, by omega⟩) hg⟩
  -- the count over `range M` is the same
  have h3 : D.gapCount D.nU Q K = D.gapCount M Q K := by
    unfold gapCount
    congr 1
    ext u
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2, h4⟩
      refine ⟨?_, h2, h4⟩
      by_contra hu
      apply h4
      intro v hv hg
      have := D.GU_lt h0 hg
      have := (mem_Icc.1 hv).1
      omega
  rw [hfil, le_div_iff₀ he']
  rw [h3] at h2
  nlinarith

end PathData

namespace PathData

variable (D : PathData)

/-- The excess bound for (4.4), with `c = B + 4 log B`. -/
def cB (B : ℕ) : ℝ := (B : ℝ) + 4 * logb 2 B

theorem cB_nonneg {B : ℕ} (hB : 1 ≤ B) : 0 ≤ cB B := by
  unfold cB
  have : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have := logb_nonneg (b := 2) one_lt_two this
  positivity

/-- Excess of the ordinary information from position `k` along the path. -/
def excD (B : ℕ) (k : ℕ) : ℝ := exc D.J D.ord D.n B (cB B) k

/-- If (4.4) fails for the segment ending before unit `j`, the excesses of the ordinary
positions in the segment exceed `e K`. -/
theorem excess_of_not_cond_eq4_4 (K B : ℕ) (e : ℝ) (hB : 1 ≤ B) (j : ℕ) (h : ¬ D.Cond_eq4_4 K B e j) :
    e * K < ∑ k ∈ range D.n, if D.InSeg K j k ∧ D.ord k then D.excD B k else 0 := by
  unfold Cond_eq4_4 at h
  push_neg at h
  obtain ⟨F, hF1, hF2, hlt⟩ := h
  have hc := cB_nonneg hB
  set I : ℕ → Finset ℕ := fun t => (Ico t (t + B)).filter D.ord with hI
  have h1 : ∀ t ∈ F, ∑ i ∈ I t, D.J i ≤ cB B + ∑ k ∈ I t, D.excD B k := by
    intro t ht
    have htn : t + B ≤ D.n := by
      have := (hF1 t ht (t + B - 1) (mem_Ico.2 ⟨by omega, by omega⟩)).1
      omega
    exact interval_le D.J D.ord D.n B (cB B) hc t htn
  have h2 : ∑ t ∈ F, ∑ i ∈ I t, D.J i ≤ F.card * cB B + ∑ t ∈ F, ∑ k ∈ I t, D.excD B k := by
    calc ∑ t ∈ F, ∑ i ∈ I t, D.J i ≤ ∑ t ∈ F, (cB B + ∑ k ∈ I t, D.excD B k) := sum_le_sum h1
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hdisj : (↑F : Set ℕ).PairwiseDisjoint I := by
    intro t ht t' ht' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [hI, mem_filter, mem_Ico] at hk hk'
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := hF2 t ht t' ht' hl; omega
    · have := hF2 t' ht' t ht hl; omega
  have h3 : ∑ t ∈ F, ∑ k ∈ I t, D.excD B k ≤
      ∑ k ∈ range D.n, if D.InSeg K j k ∧ D.ord k then D.excD B k else 0 := by
    rw [← sum_biUnion hdisj, ← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      rw [mem_biUnion] at hk
      obtain ⟨t, ht, hk⟩ := hk
      simp only [hI, mem_filter] at hk
      have := hF1 t ht k hk.1
      rw [mem_filter, mem_range]
      exact ⟨this.1, this.2, hk.2⟩
    · intro k _ _; exact exc_nonneg _ _ _ _ _ _
  unfold cB at h2
  linarith

/-- (4.4) fails for few segments. -/
theorem card_not_cond_eq4_4_le (K B : ℕ) (e : ℝ) (he : 0 < e) (hK : 0 < K) (hB : 1 ≤ B) :
    (((range D.nU).filter fun j => ¬ D.Cond_eq4_4 K B e j).card : ℝ) ≤
      (∑ k ∈ range D.n, if D.ord k then D.excD B k else 0) / e := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set X : ℕ → ℝ := fun j => ∑ k ∈ range D.n, if D.InSeg K j k ∧ D.ord k then D.excD B k else 0
  have hX : ∀ j, 0 ≤ X j := fun j => sum_nonneg fun k _ => by
    split_ifs
    · exact exc_nonneg _ _ _ _ _ _
    · exact le_refl 0
  have hsub : ((range D.nU).filter fun j => ¬ D.Cond_eq4_4 K B e j) ⊆
      (range D.nU).filter fun j => e * K < X j := by
    intro j hj
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, D.excess_of_not_cond_eq4_4 K B e hB j hj.2⟩
  have h0 := card_le_card hsub
  have h1 := card_lt_mul_le_sum (range D.nU) X (fun j _ => hX j) (e * K) (by positivity)
  have h2 := sum_seg_le D.nU D.n K (U D.st) (fun k => if D.ord k then D.excD B k else 0)
    (fun k => by split_ifs; exact exc_nonneg _ _ _ _ _ _; exact le_refl 0)
  have e3 : ∑ j ∈ range D.nU, X j = ∑ j ∈ range D.nU, ∑ k ∈ range D.n,
      (if U D.st k < j ∧ j ≤ U D.st k + K then (if D.ord k then D.excD B k else 0) else 0) := by
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    unfold InSeg
    by_cases h1 : U D.st k < j ∧ j ≤ U D.st k + K <;> by_cases h2 : D.ord k <;> simp [h1, h2]
  rw [← e3] at h2
  rw [le_div_iff₀ he]
  have h0' : (((range D.nU).filter fun j => ¬ D.Cond_eq4_4 K B e j).card : ℝ) ≤
      ((range D.nU).filter fun j => e * K < X j).card := by exact_mod_cast h0
  have h5 := mul_le_mul_of_nonneg_right h0' (by positivity : (0 : ℝ) ≤ e * K)
  have h4 : (((range D.nU).filter fun j => ¬ D.Cond_eq4_4 K B e j).card : ℝ) * e * K ≤
      (∑ k ∈ range D.n, if D.ord k then D.excD B k else 0) * K := by nlinarith
  exact le_of_mul_le_mul_right h4 hK'

/-- **Pathwise counting for §4.3.**  The good units of a path are covered by the first `K` units,
the selected complete segments, and the segments violating one of conditions 1–4. -/
theorem card_good_le (h0 : D.st 0) (K Q B M : ℕ) (g1 e e' : ℝ) (hK : 0 < K) (hB : 1 ≤ B)
    (hQK : Q ≤ K) (hM : D.nU ≤ M) (hg1 : 0 ≤ g1) (he : 0 < e) (he' : 0 < e')
    (hJ : ∀ i, 0 ≤ D.J i) :
    (((range D.nU).filter D.GU).card : ℝ) ≤
      ((Ico K D.nU).filter (D.Sel K Q B g1 e e')).card + K + (g1 * K + 1) * ((M : ℝ) / K + 1)
      + (∑ i ∈ range D.n, if ¬ D.ord i then D.J i else 0) / e
      + (D.gapCount M Q K : ℝ) / e'
      + (∑ k ∈ range D.n, if D.ord k then D.excD B k else 0) / e := by
  set G := (range D.nU).filter D.GU with hG
  set S0 := (Ico K D.nU).filter (D.Sel K Q B g1 e e')
  set B1 := G.filter fun j => (((Ico (j - K) j).filter (· ∈ G)).card : ℝ) < g1 * K
  set B2 := (range D.nU).filter fun j => e * K < D.nonOrdInfo K j
  set B3 := (range D.nU).filter fun j => D.GU j ∧ e' * K < (D.farSet K Q j).card
  set B4 := (range D.nU).filter fun j => ¬ D.Cond_eq4_4 K B e j
  have hwin : ∀ j, (Ico (j - K) j).filter D.GU = (Ico (j - K) j).filter (· ∈ G) := by
    intro j; ext u
    simp only [mem_filter, hG, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, D.GU_lt h0 h2, h2⟩
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  have hcover : G ⊆ range K ∪ S0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 := by
    intro j hj
    have hj' := mem_filter.1 hj
    have hjn := mem_range.1 hj'.1
    simp only [mem_union]
    by_cases hjK : j < K
    · left; left; left; left; left; exact mem_range.2 hjK
    by_cases hs : D.Sel K Q B g1 e e' j
    · left; left; left; left; right; exact mem_filter.2 ⟨mem_Ico.2 ⟨by omega, hjn⟩, hs⟩
    unfold Sel at hs
    by_cases c1 : g1 * K ≤ (((Ico (j - K) j).filter D.GU).card : ℝ)
    · by_cases c2 : D.nonOrdInfo K j ≤ e * K
      · by_cases c3 : ((D.farSet K Q j).card : ℝ) ≤ e' * K
        · right; refine mem_filter.2 ⟨hj'.1, fun c4 => hs ⟨by omega, hjn, hj'.2, c1, c2, c3, c4⟩⟩
        · left; right
          exact mem_filter.2 ⟨hj'.1, hj'.2, not_le.1 c3⟩
      · left; left; right; exact mem_filter.2 ⟨hj'.1, not_le.1 c2⟩
    · left; left; left; right
      rw [hwin] at c1
      exact mem_filter.2 ⟨hj, not_le.1 c1⟩
  have hcard := card_le_card hcover
  have hu : ((range K ∪ S0 ∪ B1 ∪ B2 ∪ B3 ∪ B4).card : ℝ) ≤
      K + S0.card + B1.card + B2.card + B3.card + B4.card := by
    have := card_union_le (range K ∪ S0 ∪ B1 ∪ B2 ∪ B3) B4
    have := card_union_le (range K ∪ S0 ∪ B1 ∪ B2) B3
    have := card_union_le (range K ∪ S0 ∪ B1) B2
    have := card_union_le (range K ∪ S0) B1
    have := card_union_le (range K) S0
    rw [card_range] at *
    exact_mod_cast (by omega)
  have hb1 := card_few_good_le G K M hK g1 hg1 (fun j hj => by
    have := mem_range.1 (mem_filter.1 hj).1; omega)
  have hb2 := D.card_nonOrd_le K e he hK hJ
  have hb3 := D.card_far_le h0 K Q M hQK hM e' he' hK
  have hb4 := D.card_not_cond_eq4_4_le K B e he hK hB
  have hcard' : (G.card : ℝ) ≤ ((range K ∪ S0 ∪ B1 ∪ B2 ∪ B3 ∪ B4).card : ℝ) := by
    exact_mod_cast hcard
  linarith

end PathData

/-- Splitting segment ends by the offset: under offset `o < K` (first segment of `o + 1` units),
the complete segments end before the units `j ≥ K` with `(j - 1) % K = o`. -/
theorem sum_offsets (K : ℕ) (hK : 0 < K) (s : Finset ℕ) (p : ℕ → Prop) :
    ∑ o ∈ range K, (s.filter fun j => (j - 1) % K = o ∧ p j).card = (s.filter p).card := by
  rw [card_eq_sum_card_fiberwise (f := fun j => (j - 1) % K) (t := range K)
    (fun j _ => mem_range.2 (Nat.mod_lt _ hK))]
  refine sum_congr rfl fun o _ => ?_
  congr 1
  ext j; simp only [mem_filter]; tauto

end

end Halving.Segments
