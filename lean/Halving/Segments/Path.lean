module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# §4.3: segments cut at the major positions (pathwise combinatorics)

Everything in this file concerns a single path (`PathData`): its length `n` (the stopping level
`τ`, the depth of `E`), the information `J i` of position `i` (`ι_i` of the proof of
Proposition 4.5), and the major and the good positions (good positions are major).

* `mc p`: the number of major positions before `p`; `nM = mc n`: the number of major positions of
  the path.  With `i_1 < i_2 < ⋯` the major positions, `mc (i_s) = s - 1`.
* `win K p`: for `p = i_s`, the positions of `[i_{s-K}, i_s)`, i.e. of the complete segment ending
  just before `p`; `winInfo K p` its information `a_l`.
* `Cover K B ν Λ p`: the covering condition (3.4) for this segment, with `a_* = a_l`, levels
  counted along the path.
* `Sel K B g ν Λ p`: the selection of Proposition 4.5: `p = i_s` is good with `s ≥ K + 2`, the
  segment has at least `g K` good positions, `a_l ≤ Λ K`, and (3.4) holds.
* `HasNext`, `nxt`, `Tn`: the next good position strictly after `i` and `T_i`, the information from
  `i` up to it.
* `cover_of_small`: the last paragraph but one of the proof of Proposition 4.5: (3.4) holds on a
  segment ending before a good position as soon as `∑_{T_i > Q} ι_i + ∑_{i major} Δ_i ≤ ν K/2`.
* `card_good_le`: the pathwise counting inequality behind the expectation bound of
  Proposition 4.5; `sum_nsel`: each selected segment is a complete segment for exactly one offset.
-/

@[expose] public section

namespace Halving.Segments

open Finset Real
open scoped Classical

noncomputable section

/-! ## Elementary counting -/

/-- Markov-type counting. -/
theorem card_lt_mul_le_sum (s : Finset ℕ) (X : ℕ → ℝ) (hX : ∀ j ∈ s, 0 ≤ X j) (c : ℝ)
    (hc : 0 ≤ c) : ((s.filter fun j => c < X j).card : ℝ) * c ≤ ∑ j ∈ s, X j := by
  calc ((s.filter fun j => c < X j).card : ℝ) * c = ∑ j ∈ s.filter (fun j => c < X j), c := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ s.filter (fun j => c < X j), X j := sum_le_sum fun j hj => (mem_filter.1 hj).2.le
    _ ≤ ∑ j ∈ s, X j := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun j hj _ => hX j hj

/-- Ends in `G` whose window `[j-K, j)` holds fewer than `g K` elements of `G` are at most
`(g K + 1)(N/K + 1)`. -/
theorem card_few_good_le (G : Finset ℕ) (K N : ℕ) (hK : 0 < K) (g : ℝ) (hg : 0 ≤ g)
    (hG : ∀ j ∈ G, j < N) :
    ((G.filter fun j => (((Ico (j - K) j).filter (· ∈ G)).card : ℝ) < g * K).card : ℝ) ≤
      (g * K + 1) * ((N : ℝ) / K + 1) := by
  set Bad := G.filter fun j => (((Ico (j - K) j).filter (· ∈ G)).card : ℝ) < g * K with hBad
  have hmaps : ∀ j ∈ Bad, j / K ∈ range (N / K + 1) := by
    intro j hj
    rw [mem_range]
    have := hG j (mem_filter.1 hj).1
    have := Nat.div_le_div_right (c := K) this.le
    omega
  rw [card_eq_sum_card_fiberwise hmaps]
  have hblock : ∀ b ∈ range (N / K + 1),
      ((Bad.filter fun j => j / K = b).card : ℝ) ≤ g * K + 1 := by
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
      have h2 : (((Ico (jm - K) jm).filter (· ∈ G)).card : ℝ) < g * K := (mem_filter.1 hjmB).2
      have h3 := card_erase_of_mem hjm
      have h4 : 0 < Fb.card := card_pos.2 hne
      have h5 : (Fb.card : ℝ) = ((Fb.erase jm).card : ℝ) + 1 := by
        rw [h3]; push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h4.ne')]; ring
      have h6 : ((Fb.erase jm).card : ℝ) ≤ (((Ico (jm - K) jm).filter (· ∈ G)).card : ℝ) := by
        exact_mod_cast h1
      linarith
  push_cast
  calc ∑ b ∈ range (N / K + 1), ((Bad.filter fun j => j / K = b).card : ℝ)
      ≤ ∑ b ∈ range (N / K + 1), (g * K + 1) := sum_le_sum hblock
    _ = ((N / K : ℕ) + 1 : ℝ) * (g * K + 1) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((N : ℝ) / K + 1) * (g * K + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := Nat.cast_div_le (α := ℝ) (m := N) (n := K)
        linarith
    _ = (g * K + 1) * ((N : ℝ) / K + 1) := by ring

/-- `ν = c_* g / 8` with `c_* = -log₂(1 - α)` (Proposition 4.5). -/
def nuOf (α g : ℝ) : ℝ := -logb 2 (1 - α) * g / 8

/-! ## The data of one path -/

/-- The data of one path. -/
structure PathData where
  /-- number of positions (the stopping level) -/
  n : ℕ
  /-- information of a position -/
  J : ℕ → ℝ
  /-- major positions -/
  maj : ℕ → Prop
  /-- good positions -/
  good : ℕ → Prop

namespace PathData

variable (D : PathData)

/-- The number of major positions before `p`. -/
def mc (p : ℕ) : ℕ := ((range p).filter D.maj).card

/-- The number of major positions of the path. -/
def nM : ℕ := D.mc D.n

/-- For `p = i_s` (the `s`-th major position), the positions of `[i_{s-K}, i_s)`: the positions
`i < p` with fewer than `K` major positions in `(i, p)`. -/
def win (K p : ℕ) : Finset ℕ := (range p).filter fun i => D.mc p < D.mc (i + 1) + K

/-- The information `a_l` of the segment `win K p`. -/
def winInfo (K p : ℕ) : ℝ := ∑ i ∈ D.win K p, D.J i

/-- The good positions of `win K p` outside the union of the intervals `[t, t + B)`, `t ∈ F`. -/
def uncov (K B p : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (D.win K p).filter fun i => D.good i ∧ ∀ t ∈ F, ¬ (t ≤ i ∧ i < t + B)

/-- The covering condition (3.4) for the segment `win K p` with `a_* = a_l`: for every family of
pairwise disjoint intervals `[t, t + B)` (`t ∈ F`) in the segment, with `u` good positions of the
segment outside their union, `a_l ≤ |F| (B + 4 log₂ B) + ν K + Λ u`. -/
def Cover (K B : ℕ) (ν Λ : ℝ) (p : ℕ) : Prop :=
  ∀ F : Finset ℕ, (∀ t ∈ F, ∀ i ∈ Ico t (t + B), i ∈ D.win K p) →
    (∀ t ∈ F, ∀ t' ∈ F, t < t' → t + B ≤ t') →
    D.winInfo K p ≤ F.card * ((B : ℝ) + 4 * logb 2 B) + ν * K + Λ * (D.uncov K B p F).card

/-- **The selection of Proposition 4.5**: `p = i_s` is a good position before the stopping level
with `s ≥ K + 2`, the segment `[i_{s-K}, i_s)` has at least `g K` good positions, its information
is at most `Λ K`, and (3.4) holds for it. -/
def Sel (K B : ℕ) (g ν Λ : ℝ) (p : ℕ) : Prop :=
  p < D.n ∧ D.good p ∧ K + 1 ≤ D.mc p ∧
    g * K ≤ (((D.win K p).filter D.good).card : ℝ) ∧ D.winInfo K p ≤ Λ * K ∧
    D.Cover K B ν Λ p

/-- The number of selected segments that are complete segments for the offset `o` (cuts before
`i_h, i_{h+K}, …` with `h = o + 2`). -/
def nsel (K B : ℕ) (g ν Λ : ℝ) (o : ℕ) : ℕ :=
  ((range D.n).filter fun p => D.Sel K B g ν Λ p ∧ (D.mc p - 1) % K = o).card

/-- There is a good position strictly after `i` before the stopping level. -/
def HasNext (i : ℕ) : Prop := ∃ j, i < j ∧ j < D.n ∧ D.good j

/-- The next good position strictly after `i` (or `n`). -/
def nxt (i : ℕ) : ℕ := if h : D.HasNext i then Nat.find h else D.n

/-- `T_i`: the information from `i` up to, but excluding, the next good position. -/
def Tn (i : ℕ) : ℝ := ∑ k ∈ Ico i (D.nxt i), D.J k

/-! ## Counting the major positions -/

theorem mc_zero : D.mc 0 = 0 := by simp [mc]

theorem mc_succ (i : ℕ) : D.mc (i + 1) = D.mc i + if D.maj i then 1 else 0 := by
  unfold mc
  rw [card_filter, card_filter, sum_range_succ]

theorem mc_mono {i j : ℕ} (h : i ≤ j) : D.mc i ≤ D.mc j :=
  card_le_card (filter_subset_filter _ (range_subset_range.2 h))

theorem mc_succ_of_maj {i : ℕ} (h : D.maj i) : D.mc (i + 1) = D.mc i + 1 := by
  rw [mc_succ, if_pos h]

theorem mc_succ_le (i : ℕ) : D.mc (i + 1) ≤ D.mc i + 1 := by
  rw [mc_succ]; split_ifs <;> omega

theorem mc_lt_of_maj {i j : ℕ} (hij : i < j) (h : D.maj i) : D.mc i < D.mc j := by
  have := D.mc_mono (show i + 1 ≤ j by omega)
  rw [D.mc_succ_of_maj h] at this
  omega

theorem eq_of_mc_eq {i j : ℕ} (hi : D.maj i) (hj : D.maj j) (h : D.mc i = D.mc j) : i = j := by
  rcases lt_trichotomy i j with hl | hl | hl
  · exact absurd h (D.mc_lt_of_maj hl hi).ne
  · exact hl
  · exact absurd h (D.mc_lt_of_maj hl hj).ne'

/-- The major positions in `[a, b)` number `mc b - mc a`. -/
theorem card_maj_Ico {a b : ℕ} (hab : a ≤ b) :
    ((Ico a b).filter D.maj).card = D.mc b - D.mc a := by
  have h : (range b).filter D.maj = (range a).filter D.maj ∪ (Ico a b).filter D.maj := by
    ext i
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hia : i < a
      · exact Or.inl ⟨hia, h2⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨_, h3⟩, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨h3, h2⟩
  have hd : Disjoint ((range a).filter D.maj) ((Ico a b).filter D.maj) :=
    disjoint_left.2 fun i h1 h2 => by
      simp only [mem_filter, mem_range, mem_Ico] at h1 h2; omega
  have := card_union_of_disjoint hd
  rw [← h] at this
  unfold mc
  omega

theorem mem_win {K p i : ℕ} : i ∈ D.win K p ↔ i < p ∧ D.mc p < D.mc (i + 1) + K := by
  simp [win]

/-- The segment `win K p` is closed upwards below `p`. -/
theorem win_up {K p i j : ℕ} (hi : i ∈ D.win K p) (hij : i ≤ j) (hj : j < p) : j ∈ D.win K p := by
  rw [mem_win] at hi ⊢
  have := D.mc_mono (show i + 1 ≤ j + 1 by omega)
  exact ⟨hj, by omega⟩

/-- The information of the positions of `[a, b)` is at least `c₀` times their number of major
positions, when every major position carries information at least `c₀`. -/
theorem sum_Ico_ge {c0 : ℝ} (hJ : ∀ i, 0 ≤ D.J i) (hmaj : ∀ i, D.maj i → c0 ≤ D.J i)
    {a b : ℕ} (hab : a ≤ b) : c0 * ((D.mc b - D.mc a : ℕ) : ℝ) ≤ ∑ i ∈ Ico a b, D.J i := by
  rw [← D.card_maj_Ico hab]
  calc c0 * (((Ico a b).filter D.maj).card : ℝ) = ∑ i ∈ (Ico a b).filter D.maj, c0 := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ (Ico a b).filter D.maj, D.J i := sum_le_sum fun i hi => hmaj i (mem_filter.1 hi).2
    _ ≤ ∑ i ∈ Ico a b, D.J i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun i _ _ => hJ i

/-! ## The next good position -/

theorem hasNext_of_good {i p : ℕ} (hip : i < p) (hp : p < D.n) (hg : D.good p) : D.HasNext i :=
  ⟨p, hip, hp, hg⟩

theorem nxt_spec {i : ℕ} (h : D.HasNext i) : i < D.nxt i ∧ D.nxt i < D.n ∧ D.good (D.nxt i) := by
  unfold nxt; rw [dif_pos h]; exact Nat.find_spec h

theorem not_good_of_lt_nxt {i j : ℕ} (h : D.HasNext i) (hij : i < j) (hj : j < D.nxt i) :
    ¬ D.good j := by
  intro hg
  have hn := (D.nxt_spec h).2.1
  unfold nxt at hj hn
  rw [dif_pos h] at hj hn
  exact Nat.find_min h hj ⟨hij, by omega, hg⟩

theorem nxt_le {i p : ℕ} (hip : i < p) (hp : p < D.n) (hg : D.good p) : D.nxt i ≤ p := by
  have h := D.hasNext_of_good hip hp hg
  unfold nxt; rw [dif_pos h]
  exact Nat.find_min' h ⟨hip, hp, hg⟩

/-- In the segment ending before a good position, `T_i ≤ a_l`. -/
theorem Tn_le_winInfo (hJ : ∀ i, 0 ≤ D.J i) {K p i : ℕ} (hp : p < D.n) (hg : D.good p)
    (hi : i ∈ D.win K p) : D.Tn i ≤ D.winInfo K p := by
  have hip := ((D.mem_win).1 hi).1
  have hnx := D.nxt_le hip hp hg
  unfold Tn winInfo
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rw [mem_Ico] at hk
    exact D.win_up hi hk.1 (by omega)
  · intro k _ _; exact hJ k

/-! ## The covering condition on a segment with small exceptional information -/

/-- The sum of a nonnegative function over a set covered by a finite family. -/
theorem sum_le_sum_cover (A S : Finset ℕ) (I : ℕ → Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i ∈ A, ∃ t ∈ S, i ∈ I t) : ∑ i ∈ A, f i ≤ ∑ t ∈ S, ∑ i ∈ I t, f i := by
  calc ∑ i ∈ A, f i ≤ ∑ i ∈ A, ∑ t ∈ S, (if i ∈ I t then f i else 0) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨t, ht, hit⟩ := h i hi
        have h1 := single_le_sum (f := fun t => if i ∈ I t then f i else 0)
          (fun t _ => by split_ifs; exacts [hf i, le_rfl]) ht
        simpa only [if_pos hit] using h1
    _ = ∑ t ∈ S, ∑ i ∈ A, (if i ∈ I t then f i else 0) := sum_comm
    _ ≤ ∑ t ∈ S, ∑ i ∈ I t, f i := by
        refine sum_le_sum fun t _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.1 hi).2) fun i _ _ => hf i

/-- In a set of positions with the same next good position `j` and `T_i ≤ Q`, the information is
at most `Q`: all of them lie in `[i₀, j)` for the first one `i₀`. -/
theorem sum_gap_le (hJ : ∀ i, 0 ≤ D.J i) (s : Finset ℕ) (j : ℕ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hs : ∀ i ∈ s, i < j ∧ D.nxt i = j ∧ D.Tn i ≤ Q) : ∑ i ∈ s, D.J i ≤ Q := by
  rcases s.eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty]; exact hQ
  · have h0 := hs _ (s.min'_mem hne)
    refine le_trans ?_ h0.2.2
    unfold Tn
    rw [h0.2.1]
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_Ico.2 ⟨s.min'_le i hi, (hs i hi).1⟩) fun i _ _ => hJ i

/-- **(3.4) on a segment with small exceptional information** (the proof of Proposition 4.5).
Let `p` be good, and `Δ i` bound the information of `[i, j)` beyond `B + 2 log₂ B` for good `i`
and `j ≤ i + B`.  If the information of the levels with `T_i > Q` plus the `Δ_i` of the major
positions of the segment is at most `ν K/2`, then (3.4) holds, for `Q ≤ 2 log₂ B`, `Q ≤ ν K/2` and
`Q ≤ Λ`.  The levels with `T_i ≤ Q` are grouped by their next good position (the gaps between
consecutive good positions): each gap contributes at most `Q`, and the gaps inside an interval
between its first and last good positions contribute at most `B + 2 log₂ B + Δ`.  The other gaps
end at an uncovered good position, at the first good position of an interval, or at `p`. -/
theorem cover_of_small (hJ : ∀ i, 0 ≤ D.J i) (hgm : ∀ i, D.good i → D.maj i)
    {K B Q : ℕ} {ν Λ : ℝ} (Δ : ℕ → ℝ) (hΔ0 : ∀ i, 0 ≤ Δ i)
    (hΔ : ∀ i j, D.good i → i ≤ j → j ≤ i + B → ∑ k ∈ Ico i j, D.J k ≤ B + 2 * logb 2 B + Δ i)
    (hB : 1 ≤ B) (hQB : (Q : ℝ) ≤ 2 * logb 2 B) (hQν : (Q : ℝ) ≤ ν * K / 2) (hQΛ : (Q : ℝ) ≤ Λ)
    {p : ℕ} (hp : p < D.n) (hgp : D.good p)
    (hX : ∑ i ∈ D.win K p, (if (Q : ℝ) < D.Tn i then D.J i else 0) +
      ∑ i ∈ D.win K p, (if D.maj i then Δ i else 0) ≤ ν * K / 2) :
    D.Cover K B ν Λ p := by
  intro F hF hdis
  have hL0 : 0 ≤ logb 2 (B : ℝ) := logb_nonneg (by norm_num) (by exact_mod_cast hB)
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  -- the first good position of an interval
  set F' := F.filter fun t => ∃ i, t ≤ i ∧ i < t + B ∧ D.good i with hF'
  have hex : ∀ t, ∃ m, t ∈ F' → (t ≤ m ∧ m < t + B ∧ D.good m) ∧
      ∀ i, t ≤ i → i < t + B → D.good i → m ≤ i := by
    intro t
    by_cases ht : t ∈ F'
    · have h := (mem_filter.1 ht).2
      exact ⟨Nat.find h, fun _ => ⟨Nat.find_spec h, fun i h1 h2 h3 => Nat.find_min' h ⟨h1, h2, h3⟩⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose f hf using hex
  have hfA : ∀ t ∈ F', f t ∈ D.win K p := fun t ht =>
    hF t (mem_filter.1 ht).1 _ (mem_Ico.2 ⟨(hf t ht).1.1, (hf t ht).1.2.1⟩)
  have hinj : Set.InjOn f (F' : Set ℕ) := by
    intro t ht t' ht' he
    have h1 := (hf t (mem_coe.1 ht)).1
    have h2 := (hf t' (mem_coe.1 ht')).1
    have m1 := (mem_filter.1 (mem_coe.1 ht)).1
    have m2 := (mem_filter.1 (mem_coe.1 ht')).1
    rcases lt_trichotomy t t' with hl | hl | hl
    · have := hdis t m1 t' m2 hl; omega
    · exact hl
    · have := hdis t' m2 t m1 hl; omega
  -- the ends of the remaining gaps
  set E := insert p (D.uncov K B p F ∪ F'.image f) with hE
  have hEc : (E.card : ℝ) ≤ (D.uncov K B p F).card + F'.card + 1 := by
    have h1 := card_insert_le p (D.uncov K B p F ∪ F'.image f)
    have h2 := card_union_le (D.uncov K B p F) (F'.image f)
    have h3 := card_image_le (s := F') (f := f)
    have h4 : E.card ≤ (D.uncov K B p F).card + F'.card + 1 := by rw [hE]; omega
    exact_mod_cast h4
  set A1 := (D.win K p).filter fun i => ¬ (Q : ℝ) < D.Tn i with hA1
  have hnx : ∀ i ∈ D.win K p, D.HasNext i := fun i hi =>
    D.hasNext_of_good ((D.mem_win).1 hi).1 hp hgp
  -- classification of the levels with `T_i ≤ Q`
  set A2 := A1.filter fun i => ∃ t ∈ F', i ∈ Ico (f t) (t + B) with hA2
  set A3 := A1.filter fun i => ¬ ∃ t ∈ F', i ∈ Ico (f t) (t + B) with hA3
  have hA3c : ∀ i ∈ A3, ∃ j ∈ E, i ∈ A3.filter fun i => D.nxt i = j := by
    intro i hi
    refine ⟨D.nxt i, ?_, mem_filter.2 ⟨hi, rfl⟩⟩
    have hiA := (mem_filter.1 (mem_filter.1 hi).1).1
    have hno := (mem_filter.1 hi).2
    have hip := ((D.mem_win).1 hiA).1
    have hsp := D.nxt_spec (hnx i hiA)
    have hle := D.nxt_le hip hp hgp
    rcases hle.eq_or_lt with he | hlt
    · rw [he]; exact mem_insert_self _ _
    · have hjA := D.win_up hiA hsp.1.le hlt
      apply mem_insert_of_mem
      by_cases hu : ∀ t ∈ F, ¬ (t ≤ D.nxt i ∧ D.nxt i < t + B)
      · exact mem_union_left _ (mem_filter.2 ⟨hjA, hsp.2.2, hu⟩)
      · push Not at hu
        obtain ⟨t, ht, h1, h2⟩ := hu
        have htF : t ∈ F' := mem_filter.2 ⟨ht, _, h1, h2, hsp.2.2⟩
        have hft := hf t htF
        have hfj := hft.2 _ h1 h2 hsp.2.2
        apply mem_union_right
        rcases hfj.eq_or_lt with he | hl
        · exact mem_image.2 ⟨t, htF, he⟩
        · exfalso
          apply hno
          refine ⟨t, htF, mem_Ico.2 ⟨?_, by omega⟩⟩
          by_contra hc
          exact D.not_good_of_lt_nxt (hnx i hiA) (by omega) hl hft.1.2.2
  have hS3 : ∑ i ∈ A3, D.J i ≤ E.card * (Q : ℝ) := by
    refine (sum_le_sum_cover A3 E _ D.J hJ hA3c).trans ?_
    calc ∑ j ∈ E, ∑ i ∈ A3.filter (fun i => D.nxt i = j), D.J i ≤ ∑ j ∈ E, (Q : ℝ) := by
          refine sum_le_sum fun j _ => D.sum_gap_le hJ _ j hQ0 fun i hi => ?_
          have h1 := mem_filter.1 hi
          have h2 := mem_filter.1 (mem_filter.1 h1.1).1
          exact ⟨h1.2 ▸ (D.nxt_spec (hnx i h2.1)).1, h1.2, not_lt.1 h2.2⟩
      _ = E.card * (Q : ℝ) := by rw [sum_const, nsmul_eq_mul]
  have hS2 : ∑ i ∈ A2, D.J i ≤ F'.card * ((B : ℝ) + 2 * logb 2 B) +
      ∑ i ∈ D.win K p, (if D.maj i then Δ i else 0) := by
    refine (sum_le_sum_cover A2 F' (fun t => Ico (f t) (t + B)) D.J hJ
      fun i hi => (mem_filter.1 hi).2).trans ?_
    calc ∑ t ∈ F', ∑ i ∈ Ico (f t) (t + B), D.J i
        ≤ ∑ t ∈ F', (((B : ℝ) + 2 * logb 2 B) + Δ (f t)) := by
          refine sum_le_sum fun t ht => ?_
          have h := (hf t ht).1
          exact hΔ _ _ h.2.2 h.2.1.le (by omega)
      _ = F'.card * ((B : ℝ) + 2 * logb 2 B) + ∑ i ∈ F'.image f, (if D.maj i then Δ i else 0) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_image hinj]
          congr 1
          exact sum_congr rfl fun t ht => (if_pos (hgm _ (hf t ht).1.2.2)).symm
      _ ≤ _ := by
          apply add_le_add_right
          refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => ?_
          · intro x hx
            obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
            exact hfA t ht
          · split_ifs
            exacts [hΔ0 i, le_rfl]
  have hsplit : D.winInfo K p = ∑ i ∈ D.win K p, (if (Q : ℝ) < D.Tn i then D.J i else 0) +
      (∑ i ∈ A2, D.J i + ∑ i ∈ A3, D.J i) := by
    rw [hA2, hA3, sum_filter_add_sum_filter_not, hA1, ← sum_filter, sum_filter_add_sum_filter_not]
    rfl
  have hcF : (F'.card : ℝ) ≤ F.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have hu0 : (0 : ℝ) ≤ (D.uncov K B p F).card := Nat.cast_nonneg _
  have hF0 : (0 : ℝ) ≤ F'.card := Nat.cast_nonneg _
  have e1 : (E.card : ℝ) * Q ≤ ((D.uncov K B p F).card + F'.card + 1) * Q :=
    mul_le_mul_of_nonneg_right hEc hQ0
  have e2 : ((D.uncov K B p F).card : ℝ) * Q ≤ (D.uncov K B p F).card * Λ :=
    mul_le_mul_of_nonneg_left hQΛ hu0
  have e3 : (F'.card : ℝ) * Q ≤ F'.card * (2 * logb 2 B) := mul_le_mul_of_nonneg_left hQB hF0
  have e4 : (F'.card : ℝ) * ((B : ℝ) + 4 * logb 2 B) ≤ F.card * ((B : ℝ) + 4 * logb 2 B) :=
    mul_le_mul_of_nonneg_right hcF (by positivity)
  rw [hsplit]
  nlinarith

/-! ## The pathwise counting -/

/-- Each position lies in the segments ending at at most `K` good positions. -/
theorem sum_win_le (hgm : ∀ i, D.good i → D.maj i) (K : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ p ∈ (range D.n).filter D.good, ∑ i ∈ D.win K p, f i ≤ K * ∑ i ∈ range D.n, f i := by
  have h1 : ∀ p ∈ (range D.n).filter D.good, ∑ i ∈ D.win K p, f i =
      ∑ i ∈ range D.n, (if i ∈ D.win K p then f i else 0) := by
    intro p hp
    have hpn := mem_range.1 (mem_filter.1 hp).1
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    rw [mem_filter, mem_range]
    exact ⟨fun h => ⟨((D.mem_win).1 h).1.trans hpn, h⟩, fun h => h.2⟩
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf i)
  have h2 : (((range D.n).filter D.good).filter fun p => i ∈ D.win K p).card ≤
      (Ico (D.mc (i + 1)) (D.mc (i + 1) + K)).card := by
    refine card_le_card_of_injOn D.mc ?_ ?_
    · intro p hp
      have h := (D.mem_win).1 (mem_filter.1 (mem_coe.1 hp)).2
      exact mem_coe.2 (mem_Ico.2 ⟨D.mc_mono (by omega), h.2⟩)
    · intro p hp q hq h
      exact D.eq_of_mc_eq (hgm _ (mem_filter.1 (mem_filter.1 (mem_coe.1 hp)).1).2)
        (hgm _ (mem_filter.1 (mem_filter.1 (mem_coe.1 hq)).1).2) h
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h2
  exact_mod_cast h2

/-- **Pathwise counting for Proposition 4.5.**  The good positions of a path are the selected
ends, the at most `K + 1` good positions `i_s` with `s ≤ K + 1`, those with fewer than `g K` good
positions among the preceding `K` major positions, those with `a_l > Λ K`, and those violating
(3.4), whose segments carry exceptional information more than `ν K/2` (`cover_of_small`). -/
theorem card_good_le (hJ : ∀ i, 0 ≤ D.J i) (hgm : ∀ i, D.good i → D.maj i)
    {K B Q : ℕ} {g ν Λ : ℝ} (Δ : ℕ → ℝ) (hΔ0 : ∀ i, 0 ≤ Δ i)
    (hΔ : ∀ i j, D.good i → i ≤ j → j ≤ i + B → ∑ k ∈ Ico i j, D.J k ≤ B + 2 * logb 2 B + Δ i)
    (hK : 0 < K) (hB : 1 ≤ B) (hg : 0 ≤ g) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hQB : (Q : ℝ) ≤ 2 * logb 2 B) (hQν : (Q : ℝ) ≤ ν * K / 2) (hQΛ : (Q : ℝ) ≤ Λ) :
    (((range D.n).filter D.good).card : ℝ) ≤
      ((range D.n).filter (D.Sel K B g ν Λ)).card + (K + 1) + (g * K + 1) * ((D.nM : ℝ) / K + 1)
        + (∑ i ∈ range D.n, D.J i) / Λ
        + 2 * (∑ i ∈ range D.n, ((if D.HasNext i ∧ (Q : ℝ) < D.Tn i ∧ D.Tn i ≤ Λ * K then D.J i
            else 0) + (if D.maj i then Δ i else 0))) / ν := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set G := (range D.n).filter D.good with hGdef
  have hGm : ∀ p ∈ G, D.maj p := fun p hp => hgm p (mem_filter.1 hp).2
  have hinj : ∀ s : Finset ℕ, s ⊆ G → Set.InjOn D.mc (s : Set ℕ) := fun s hs p hp q hq h =>
    D.eq_of_mc_eq (hGm p (hs (mem_coe.1 hp))) (hGm q (hs (mem_coe.1 hq))) h
  set x : ℕ → ℝ := fun i => (if D.HasNext i ∧ (Q : ℝ) < D.Tn i ∧ D.Tn i ≤ Λ * K then D.J i
    else 0) + (if D.maj i then Δ i else 0) with hx
  have hx0 : ∀ i, 0 ≤ x i := by
    intro i
    simp only [hx]
    have := hJ i
    have := hΔ0 i
    split_ifs <;> linarith
  -- the positions `i_s` with `s ≤ K + 1`
  set G2 := G.filter fun p => D.mc p ≤ K with hG2
  have c2 : (G2.card : ℝ) ≤ K + 1 := by
    have h : G2.card ≤ (range (K + 1)).card := by
      refine card_le_card_of_injOn D.mc ?_ (hinj G2 (filter_subset _ _))
      intro p hp
      have := (mem_filter.1 (mem_coe.1 hp)).2
      exact mem_coe.2 (mem_range.2 (by omega))
    rw [card_range] at h
    exact_mod_cast h
  -- few good positions
  set G3 := G.filter fun p => (((D.win K p).filter D.good).card : ℝ) < g * K with hG3
  have c3 : (G3.card : ℝ) ≤ (g * K + 1) * ((D.nM : ℝ) / K + 1) := by
    have hlt : ∀ j ∈ G.image D.mc, j < D.nM := by
      intro j hj
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hj
      exact D.mc_lt_of_maj (mem_range.1 (mem_filter.1 hp).1) (hGm p hp)
    refine le_trans ?_ (card_few_good_le (G.image D.mc) K D.nM hK g hg hlt)
    rw [← card_image_of_injOn (hinj G3 (filter_subset _ _))]
    refine Nat.cast_le.2 (card_le_card ?_)
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hj
    have hpG := (mem_filter.1 hp).1
    refine mem_filter.2 ⟨mem_image_of_mem _ hpG, lt_of_le_of_lt ?_ (mem_filter.1 hp).2⟩
    refine Nat.cast_le.2 (le_trans (card_le_card (t := ((D.win K p).filter D.good).image D.mc) ?_)
      card_image_le)
    intro y hy
    rw [mem_filter, mem_Ico] at hy
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hy.2
    have hqp : q < p := by
      by_contra hc
      have := D.mc_mono (not_lt.1 hc)
      omega
    refine mem_image_of_mem _ (mem_filter.2 ⟨(D.mem_win).2 ⟨hqp, ?_⟩, (mem_filter.1 hq).2⟩)
    rw [D.mc_succ_of_maj (hGm q hq)]
    omega
  -- large information
  set G4 := G.filter fun p => Λ * K < D.winInfo K p with hG4
  have c4 : (G4.card : ℝ) ≤ (∑ i ∈ range D.n, D.J i) / Λ := by
    rw [le_div_iff₀ hΛ]
    have h1 := card_lt_mul_le_sum G (D.winInfo K) (fun p _ => sum_nonneg fun i _ => hJ i) (Λ * K)
      (by positivity)
    have h2 := D.sum_win_le hgm K D.J hJ
    have h3 : ((G4.card : ℝ) * Λ) * K ≤ (∑ i ∈ range D.n, D.J i) * K := by
      calc ((G4.card : ℝ) * Λ) * K = (G4.card : ℝ) * (Λ * K) := by ring
        _ ≤ ∑ p ∈ G, D.winInfo K p := h1
        _ ≤ K * ∑ i ∈ range D.n, D.J i := h2
        _ = _ := mul_comm _ _
    exact le_of_mul_le_mul_right h3 hKr
  -- exceptional information
  set G5 := G.filter fun p => ν * K / 2 < ∑ i ∈ D.win K p, x i with hG5
  have c5 : (G5.card : ℝ) ≤ 2 * (∑ i ∈ range D.n, x i) / ν := by
    rw [le_div_iff₀ hν]
    have h1 := card_lt_mul_le_sum G (fun p => ∑ i ∈ D.win K p, x i)
      (fun p _ => sum_nonneg fun i _ => hx0 i) (ν * K / 2) (by positivity)
    have h2 := D.sum_win_le hgm K x hx0
    have h3 : ((G5.card : ℝ) * ν) * K ≤ (2 * ∑ i ∈ range D.n, x i) * K := by
      have h4 : (G5.card : ℝ) * (ν * K / 2) ≤ K * ∑ i ∈ range D.n, x i := h1.trans h2
      linarith
    exact le_of_mul_le_mul_right h3 hKr
  -- the remaining good positions are selected
  have hsub : G ⊆ (range D.n).filter (D.Sel K B g ν Λ) ∪ G2 ∪ G3 ∪ G4 ∪ G5 := by
    intro p hp
    have hpn := mem_range.1 (mem_filter.1 hp).1
    have hpg := (mem_filter.1 hp).2
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩ := hc
    have k2 : K + 1 ≤ D.mc p := by
      by_contra h; exact n2 (mem_filter.2 ⟨hp, by omega⟩)
    have k3 : g * K ≤ (((D.win K p).filter D.good).card : ℝ) := by
      by_contra h; exact n3 (mem_filter.2 ⟨hp, not_le.1 h⟩)
    have k4 : D.winInfo K p ≤ Λ * K := by
      by_contra h; exact n4 (mem_filter.2 ⟨hp, not_le.1 h⟩)
    have k5 : ∑ i ∈ D.win K p, x i ≤ ν * K / 2 := by
      by_contra h; exact n5 (mem_filter.2 ⟨hp, not_le.1 h⟩)
    refine n1 (mem_filter.2 ⟨mem_range.2 hpn, hpn, hpg, k2, k3, k4, ?_⟩)
    refine D.cover_of_small hJ hgm Δ hΔ0 hΔ hB hQB hQν hQΛ hpn hpg ?_
    rw [← sum_add_distrib]
    refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) k5
    have a1 := D.hasNext_of_good ((D.mem_win).1 hi).1 hpn hpg
    have a2 := (D.Tn_le_winInfo hJ hpn hpg hi).trans k4
    simp only [hx, a1, a2, true_and, and_true]
  have c0 : (G.card : ℝ) ≤ ((range D.n).filter (D.Sel K B g ν Λ)).card + G2.card + G3.card +
      G4.card + G5.card := by
    have h1 := card_le_card hsub
    have u1 := card_union_le ((range D.n).filter (D.Sel K B g ν Λ) ∪ G2 ∪ G3 ∪ G4) G5
    have u2 := card_union_le ((range D.n).filter (D.Sel K B g ν Λ) ∪ G2 ∪ G3) G4
    have u3 := card_union_le ((range D.n).filter (D.Sel K B g ν Λ) ∪ G2) G3
    have u4 := card_union_le ((range D.n).filter (D.Sel K B g ν Λ)) G2
    have h2 : G.card ≤ ((range D.n).filter (D.Sel K B g ν Λ)).card + G2.card + G3.card +
      G4.card + G5.card := by omega
    exact_mod_cast h2
  linarith

/-- **Each selected segment is a complete segment for exactly one offset.** -/
theorem sum_nsel {K : ℕ} (hK : 0 < K) (B : ℕ) (g ν Λ : ℝ) :
    ∑ o ∈ range K, (D.nsel K B g ν Λ o : ℝ) = ((range D.n).filter (D.Sel K B g ν Λ)).card := by
  rw [← Nat.cast_sum]
  congr 1
  unfold nsel
  rw [card_eq_sum_card_fiberwise (f := fun p => (D.mc p - 1) % K) (t := range K)
    (fun p _ => mem_range.2 (Nat.mod_lt _ hK))]
  refine sum_congr rfl fun o _ => ?_
  congr 1
  ext p; simp only [mem_filter]; tauto

end PathData

end

end Halving.Segments
