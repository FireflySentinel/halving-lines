import Halving.Segments.Maximal
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# §4.3: the selected segments

For each flag `ω` the path data `pathOf` consists of the stopping level `τ ω`, the actual
informations `J i ω`, the greedy unit starts built from the major positions
(`λ₀ ≤ sb`), the ordinary positions (`λ ≤ sb`) and the good positions.

* `segments_main`: with offsets `o < K` (first segment of `o+1` units, then segments of `K`
  units), the sum over the `K` offsets of the expected number of selected complete segments is at
  least `G₀ - K - (g₁K+1)(M/K+1) - ε₂/e - ζ/e' - 2(Θ/c(λ)+1)/(e B⁴)`.  Here `G₀` bounds the
  expected number of good positions below (Lemma 4.4), `ε₂` bounds the expected non-ordinary
  information (from (4.3) at `λ`), `ζ` bounds the expected gap count of the look-ahead requirement, and `M` bounds
  the number of units on every path.
* `PathData.nextCount` (`n_t`), `PathData.gapCount_eq_sum` (the gap count is `∑_{Q<t≤K} n_t`) and
  `exists_subseq_tail`: the look-ahead requirement as in the proof of Proposition 4.5.  Along a
  subsequence the frequencies of `n_t` converge to `c_t` for every `t`, `∑ c_t` is bounded, and
  one `Q` (independent of `K`) makes `∑_{Q<t≤K}` of the frequencies small eventually.
-/

namespace Halving.Segments

open Finset Real Filter Topology
open scoped Classical

noncomputable section

namespace FlagTree

variable {Ω : Type*} [Fintype Ω] (T : FlagTree Ω)

/-- The path data of the flag `ω`. -/
def pathOf (τ : Ω → ℕ) (lam0 lam : ℝ) (good : ℕ → Ω → Prop) (ω : Ω) : PathData where
  n := τ ω
  st := IsStart (fun i => T.J i ω) (fun i => lam0 ≤ T.sb i ω)
  J := fun i => T.J i ω
  ord := fun i => lam ≤ T.sb i ω
  good := fun i => good i ω

/-- Good units are in bijection with good positions (good positions are major, hence single-position
units). -/
theorem card_GU_eq (τ : Ω → ℕ) (lam0 lam : ℝ) (good : ℕ → Ω → Prop)
    (hgood : ∀ i ω, good i ω → lam0 ≤ T.sb i ω) (ω : Ω) :
    (((range (T.pathOf τ lam0 lam good ω).nU).filter (T.pathOf τ lam0 lam good ω).GU).card : ℝ) =
      ∑ i ∈ range (τ ω), if good i ω then 1 else 0 := by
  set D := T.pathOf τ lam0 lam good ω with hD
  have h0 : D.st 0 := isStart_zero _ _
  rw [sum_boole]
  have himg : (range D.nU).filter D.GU = ((range (τ ω)).filter fun i => good i ω).image (U D.st) := by
    ext u
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨-, i, hi, rfl, hg⟩; exact ⟨i, ⟨hi, hg⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hg⟩, rfl⟩
      exact ⟨U_lt D.st h0 hi, i, hi, rfl, hg⟩
  rw [himg, card_image_of_injOn]
  intro i hi i' hi' he
  simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hi hi'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have := U_lt_of_start D.st h0 hl (isStart_of_maj _ _ (hgood i' ω hi'.2))
    exact absurd he this.ne
  · have := U_lt_of_start D.st h0 hl (isStart_of_maj _ _ (hgood i ω hi.2))
    exact absurd he.symm this.ne

theorem two_rpow_neg_cB {B : ℕ} (hB : 1 ≤ B) :
    (2 : ℝ) ^ (-(PathData.cB B - B)) = 1 / (B : ℝ) ^ 4 := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  unfold PathData.cB
  rw [show -((B : ℝ) + 4 * logb 2 B - B) = -(logb 2 B * 4) by ring, rpow_neg two_pos.le,
    rpow_mul two_pos.le, rpow_logb two_pos (by norm_num) hB', one_div]
  norm_num

/-- **§4.3, selected segments.**  Sum over the `K` offsets of the expected number of selected
complete segments. -/
theorem segments_main (τ : Ω → ℕ) (hτ : T.IsStop τ) (Θ : ℝ) (hΘ : 0 ≤ Θ)
    (hthr : ∀ ω i, i < τ ω → (2 : ℝ) ^ (-Θ) < T.cm i ω)
    (lam0 lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1)
    (good : ℕ → Ω → Prop) (hgood : ∀ i ω, good i ω → lam0 ≤ T.sb i ω)
    (K Q B M : ℕ) (g1 e e' ε2 ζ G0 : ℝ) (hK : 0 < K) (hB : 1 ≤ B) (hQK : Q ≤ K)
    (hg1 : 0 ≤ g1) (he : 0 < e) (he' : 0 < e')
    (hM : ∀ ω, (T.pathOf τ lam0 lam good ω).nU ≤ M)
    (h2 : T.E (fun ω => ∑ i ∈ range (τ ω), if T.sb i ω < lam then T.J i ω else 0) ≤ ε2)
    (hz : T.E (fun ω => ((T.pathOf τ lam0 lam good ω).gapCount M Q K : ℝ)) ≤ ζ)
    (hG : G0 ≤ T.E (fun ω => ∑ i ∈ range (τ ω), if good i ω then 1 else 0)) :
    G0 - K - (g1 * K + 1) * ((M : ℝ) / K + 1) - ε2 / e - ζ / e'
        - 2 * (Θ / (-logb 2 (1 - lam)) + 1) / (e * (B : ℝ) ^ 4) ≤
      ∑ o ∈ range K, T.E (fun ω => ((((Ico K (T.pathOf τ lam0 lam good ω).nU).filter
        fun j => (j - 1) % K = o ∧ (T.pathOf τ lam0 lam good ω).Sel K Q B g1 e e' j).card : ℕ)
          : ℝ)) := by
  set D := T.pathOf τ lam0 lam good with hD
  -- the sum over offsets is the number of selected segments
  have hoff : ∀ ω, (∑ o ∈ range K, ((((Ico K (D ω).nU).filter
      fun j => (j - 1) % K = o ∧ (D ω).Sel K Q B g1 e e' j).card : ℕ) : ℝ)) =
      (((Ico K (D ω).nU).filter ((D ω).Sel K Q B g1 e e')).card : ℝ) := by
    intro ω; rw [← Nat.cast_sum, sum_offsets K hK]
  have hsumE : ∑ o ∈ range K, T.E (fun ω => ((((Ico K (D ω).nU).filter
      fun j => (j - 1) % K = o ∧ (D ω).Sel K Q B g1 e e' j).card : ℕ) : ℝ)) =
      T.E (fun ω => (((Ico K (D ω).nU).filter ((D ω).Sel K Q B g1 e e')).card : ℝ)) := by
    unfold E
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [← mul_sum, hoff ω]
  rw [hsumE]
  -- pathwise inequality
  have hpath : ∀ ω, (∑ i ∈ range (τ ω), if good i ω then (1 : ℝ) else 0) ≤
      (((Ico K (D ω).nU).filter ((D ω).Sel K Q B g1 e e')).card : ℝ) + K
        + (g1 * K + 1) * ((M : ℝ) / K + 1)
        + (∑ i ∈ range (τ ω), if T.sb i ω < lam then T.J i ω else 0) / e
        + ((D ω).gapCount M Q K : ℝ) / e'
        + (∑ k ∈ range (τ ω), if lam ≤ T.sb k ω then
            exc (fun i => T.J i ω) (fun i => lam ≤ T.sb i ω) (τ ω) B (PathData.cB B) k else 0) / e := by
    intro ω
    rw [← T.card_GU_eq τ lam0 lam good hgood ω]
    have := (D ω).card_good_le (isStart_zero _ _) K Q B M g1 e e' hK hB hQK (hM ω) hg1 he he'
      (fun i => T.infoP_nonneg triv i ω)
    have e1 : (∑ i ∈ range (D ω).n, if ¬ (D ω).ord i then (D ω).J i else 0) =
        ∑ i ∈ range (τ ω), if T.sb i ω < lam then T.J i ω else 0 := by
      refine sum_congr rfl fun i _ => ?_
      show (if ¬ lam ≤ T.sb i ω then T.J i ω else 0) = _
      by_cases h : T.sb i ω < lam
      · rw [if_pos (not_le.2 h), if_pos h]
      · rw [if_neg (fun h' => h (not_le.1 h')), if_neg h]
    rw [e1] at this
    exact this
  -- expectation of the excess term
  have hord : ∀ i ω ω', T.key i ω' = T.key i ω → (lam ≤ T.sb i ω' ↔ lam ≤ T.sb i ω) := by
    intro i ω ω' h; rw [T.sb_congr h]
  have hexc := T.E_sum_exc_le (ord := fun i ω => lam ≤ T.sb i ω) hτ hord lam hlam
    (fun i ω h => h) B (PathData.cB B)
  rw [two_rpow_neg_cB hB] at hexc
  have hcount : T.E (fun ω => ∑ k ∈ range (τ ω), if lam ≤ T.sb k ω then (1 : ℝ) else 0) ≤
      Θ / (-logb 2 (1 - lam)) + 1 := by
    calc _ ≤ T.E (fun _ => Θ / (-logb 2 (1 - lam)) + 1) :=
          T.E_mono fun ω => T.count_major_le τ Θ hΘ hthr lam hlam hlam1 ω
      _ = _ := T.E_const _
  have hB4 : (0 : ℝ) < (B : ℝ) ^ 4 := by
    have : (0 : ℝ) < B := by exact_mod_cast hB
    positivity
  have hexc' : T.E (fun ω => ∑ k ∈ range (τ ω), if lam ≤ T.sb k ω then
      exc (fun i => T.J i ω) (fun i => lam ≤ T.sb i ω) (τ ω) B (PathData.cB B) k else 0) ≤
      2 * (1 / (B : ℝ) ^ 4) * (Θ / (-logb 2 (1 - lam)) + 1) :=
    hexc.trans (mul_le_mul_of_nonneg_left hcount (by positivity))
  -- integrate the pathwise inequality
  have hE := T.E_mono hpath
  simp only [T.E_add, T.E_const] at hE
  have ediv : ∀ f : Ω → ℝ, ∀ c : ℝ, T.E (fun ω => f ω / c) = T.E f / c := by
    intro f c; simp only [div_eq_mul_inv]; rw [show (fun ω => f ω * c⁻¹) = fun ω => c⁻¹ * f ω
      from funext fun ω => mul_comm _ _, T.E_const_mul]; ring
  rw [ediv, ediv, ediv] at hE
  have t2 : T.E (fun ω => ∑ i ∈ range (τ ω), if T.sb i ω < lam then T.J i ω else 0) / e ≤
      ε2 / e := div_le_div_of_nonneg_right h2 he.le
  have t3 : T.E (fun ω => ((D ω).gapCount M Q K : ℝ)) / e' ≤ ζ / e' :=
    div_le_div_of_nonneg_right hz he'.le
  have t4 : T.E (fun ω => ∑ k ∈ range (τ ω), if lam ≤ T.sb k ω then
      exc (fun i => T.J i ω) (fun i => lam ≤ T.sb i ω) (τ ω) B (PathData.cB B) k else 0) / e ≤
      2 * (Θ / (-logb 2 (1 - lam)) + 1) / (e * (B : ℝ) ^ 4) := by
    rw [div_le_iff₀ he]
    calc _ ≤ 2 * (1 / (B : ℝ) ^ 4) * (Θ / (-logb 2 (1 - lam)) + 1) := hexc'
      _ = 2 * (Θ / (-logb 2 (1 - lam)) + 1) / (e * (B : ℝ) ^ 4) * e := by
          field_simp
  linarith

/-- Some offset achieves the average. -/
theorem exists_offset (τ : Ω → ℕ) (lam0 lam : ℝ) (good : ℕ → Ω → Prop) (K Q B : ℕ)
    (g1 e e' : ℝ) (hK : 0 < K) (b : ℝ)
    (h : b ≤ ∑ o ∈ range K, T.E (fun ω => ((((Ico K (T.pathOf τ lam0 lam good ω).nU).filter
        fun j => (j - 1) % K = o ∧ (T.pathOf τ lam0 lam good ω).Sel K Q B g1 e e' j).card : ℕ)
          : ℝ))) :
    ∃ o < K, b / K ≤ T.E (fun ω => ((((Ico K (T.pathOf τ lam0 lam good ω).nU).filter
        fun j => (j - 1) % K = o ∧ (T.pathOf τ lam0 lam good ω).Sel K Q B g1 e e' j).card : ℕ)
          : ℝ)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  by_contra hne
  push_neg at hne
  have : ∑ o ∈ range K, T.E (fun ω => ((((Ico K (T.pathOf τ lam0 lam good ω).nU).filter
        fun j => (j - 1) % K = o ∧ (T.pathOf τ lam0 lam good ω).Sel K Q B g1 e e' j).card : ℕ)
          : ℝ)) < ∑ o ∈ range K, b / K :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.2 hK⟩ fun o ho => hne o (mem_range.1 ho)
  rw [sum_const, card_range, nsmul_eq_mul] at this
  field_simp at this
  linarith

end FlagTree

/-! ## The look-ahead requirement: the counts `n_t` and their limits

Proposition 4.5, first fact.  For each `t` let `n_t` count the units whose next good unit is
exactly `t` places ahead (a good unit is its own next good unit, `t = 0`).  A unit of a candidate
segment that violates the look-ahead requirement has its next good unit at a distance `t` with
`Q < t ≤ K`, since the segment is followed by a good unit; so the gap count of `card_good_le` is
`∑_{Q<t≤K} n_t` (`gapCount_eq_sum`).  Along a subsequence `E n_t / M → c_t` for every `t`, with
`∑ c_t ≤ 1`, and `Q` is chosen from the tails of `∑ c_t`, independently of `K`
(`exists_subseq_tail`). -/

namespace PathData

variable (D : PathData)

/-- The next good unit from `u` on is exactly `t` places ahead. -/
def NextAt (u t : ℕ) : Prop := D.GU (u + t) ∧ ∀ s < t, ¬ D.GU (u + s)

/-- `n_t`: the number of units `u < M` whose next good unit is exactly `t` places ahead. -/
def nextCount (M t : ℕ) : ℕ := ((range M).filter fun u => D.NextAt u t).card

theorem nextAt_unique {u t t' : ℕ} (h : D.NextAt u t) (h' : D.NextAt u t') : t = t' := by
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exact absurd h.1 (h'.2 t hlt)
  · exact heq
  · exact absurd h'.1 (h.2 t' hgt)

/-- For one unit, the number of `t ∈ (Q, K]` at which its next good unit lies is the indicator
of "no good unit in `[u, u+Q]` but one in `[u, u+K]`". -/
theorem card_nextAt_Ioc (u Q K : ℕ) :
    (((Ioc Q K).filter fun t => D.NextAt u t).card : ℝ) =
      if D.NoGood Q u ∧ ¬ D.NoGood K u then 1 else 0 := by
  by_cases hq : D.NoGood Q u ∧ ¬ D.NoGood K u
  · rw [if_pos hq]
    obtain ⟨hQ, hK⟩ := hq
    have hK' : ∃ v ∈ Icc u (u + K), D.GU v := by
      by_contra hc; push_neg at hc; exact hK hc
    obtain ⟨v, hv, hgv⟩ := hK'
    have hv' := mem_Icc.1 hv
    have hex : ∃ t, D.GU (u + t) := ⟨v - u, by rwa [show u + (v - u) = v by omega]⟩
    set t0 := Nat.find hex with ht0
    have hnext : D.NextAt u t0 := ⟨Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
    have hle : t0 ≤ K := by
      have := Nat.find_min' hex (show D.GU (u + (v - u)) by rwa [show u + (v - u) = v by omega])
      omega
    have hgt : Q < t0 := by
      by_contra hc; push_neg at hc
      exact hQ (u + t0) (mem_Icc.2 ⟨by omega, by omega⟩) hnext.1
    have : (Ioc Q K).filter (fun t => D.NextAt u t) = {t0} := by
      ext t
      simp only [mem_filter, mem_Ioc, mem_singleton]
      constructor
      · rintro ⟨-, ht⟩; exact D.nextAt_unique ht hnext
      · rintro rfl; exact ⟨⟨hgt, hle⟩, hnext⟩
    rw [this, card_singleton, Nat.cast_one]
  · rw [if_neg hq]
    norm_cast
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t ht hn
    rw [mem_Ioc] at ht
    apply hq
    refine ⟨fun v hv hg => ?_, fun hK => hK (u + t) (mem_Icc.2 ⟨by omega, by omega⟩) hn.1⟩
    have hv' := mem_Icc.1 hv
    exact hn.2 (v - u) (by omega) (by rwa [show u + (v - u) = v by omega])

/-- The gap count is `∑_{Q<t≤K} n_t`. -/
theorem gapCount_eq_sum (M Q K : ℕ) :
    (D.gapCount M Q K : ℝ) = ∑ t ∈ Ioc Q K, (D.nextCount M t : ℝ) := by
  have h1 : (D.gapCount M Q K : ℝ) =
      ∑ u ∈ range M, (if D.NoGood Q u ∧ ¬ D.NoGood K u then (1 : ℝ) else 0) := by
    unfold gapCount; rw [sum_boole]
  have h2 : ∀ t, (D.nextCount M t : ℝ) =
      ∑ u ∈ range M, (if D.NextAt u t then (1 : ℝ) else 0) := by
    intro t; unfold nextCount; rw [sum_boole]
  rw [h1]
  simp_rw [h2]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← D.card_nextAt_Ioc u Q K, sum_boole]

/-- Every unit is counted by at most one `n_t`: `∑_{t<T} n_t ≤ M`. -/
theorem sum_nextCount_le (M T : ℕ) : ∑ t ∈ range T, (D.nextCount M t : ℝ) ≤ M := by
  have h2 : ∀ t, (D.nextCount M t : ℝ) =
      ∑ u ∈ range M, (if D.NextAt u t then (1 : ℝ) else 0) := by
    intro t; unfold nextCount; rw [sum_boole]
  simp_rw [h2]
  rw [sum_comm]
  calc ∑ u ∈ range M, ∑ t ∈ range T, (if D.NextAt u t then (1 : ℝ) else 0)
      ≤ ∑ _u ∈ range M, (1 : ℝ) := by
        refine sum_le_sum fun u _ => ?_
        rw [sum_boole]
        exact_mod_cast card_le_one.2 fun a ha b hb =>
          D.nextAt_unique (mem_filter.1 ha).2 (mem_filter.1 hb).2
    _ = M := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]

end PathData

/-- **The limits `c_t` (Proposition 4.5).**  Let `a m t ≥ 0` (the expected frequency of the
units whose next good unit is exactly `t` places ahead) have partial sums `∑_{t<T} a m t ≤ C`.
Along a subsequence `a m t → c_t` for every `t`; then `∑ c_t ≤ C`, so for every `δ > 0` there is
`Q` with `∑_{t>Q} c_t < δ/2`, and for every `K` eventually `∑_{Q<t≤K} a m t ≤ δ`.  The choice of
`Q` does not depend on `K`. -/
theorem exists_subseq_tail (a : ℕ → ℕ → ℝ) (C : ℝ) (ha0 : ∀ m t, 0 ≤ a m t)
    (hsum : ∀ m T, ∑ t ∈ range T, a m t ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ δ : ℝ, 0 < δ → ∃ Q : ℕ, ∀ K : ℕ,
      ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∑ t ∈ Ioc Q K, a (φ m) t ≤ δ := by
  have haC : ∀ m t, a m t ≤ C := fun m t => by
    have h := hsum m (t + 1)
    rw [sum_range_succ] at h
    have : 0 ≤ ∑ s ∈ range t, a m s := sum_nonneg fun s _ => ha0 m s
    linarith
  let x : ℕ → (ℕ → Set.Icc (0 : ℝ) C) := fun m t => ⟨a m t, ha0 m t, haC m t⟩
  obtain ⟨c', -, φ, hφ, hlim⟩ := (isCompact_univ (X := ℕ → Set.Icc (0 : ℝ) C)).tendsto_subseq
    (x := x) (fun _ => Set.mem_univ _)
  have hlimt : ∀ t, Tendsto (fun m => a (φ m) t) atTop (𝓝 (c' t : ℝ)) := by
    intro t
    have h1 := (continuous_apply t).continuousAt.tendsto.comp hlim
    exact (continuous_subtype_val.tendsto _).comp h1
  set c : ℕ → ℝ := fun t => (c' t : ℝ) with hc
  have hc0 : ∀ t, 0 ≤ c t := fun t => (c' t).2.1
  -- the partial sums of the limits are at most `C`
  set S : ℕ → ℝ := fun T => ∑ t ∈ range T, c t with hS
  have hcsum : ∀ T, S T ≤ C := fun T =>
    le_of_tendsto' (tendsto_finset_sum _ fun t _ => hlimt t) fun m => hsum (φ m) T
  have hbdd : BddAbove (Set.range S) := ⟨C, by rintro _ ⟨T, rfl⟩; exact hcsum T⟩
  refine ⟨φ, hφ, fun δ hδ => ?_⟩
  -- the tail of `∑ c_t` after `Q` is less than `δ/2`
  obtain ⟨Q, hQ0⟩ : ∃ Q, (⨆ T, S T) - δ / 2 < S Q :=
    exists_lt_of_lt_ciSup (by linarith)
  have hQ : (⨆ T, S T) - δ / 2 < S (Q + 1) := by
    have : S Q ≤ S (Q + 1) := by
      show ∑ t ∈ range Q, c t ≤ ∑ t ∈ range (Q + 1), c t
      rw [sum_range_succ]; linarith [hc0 Q]
    linarith
  refine ⟨Q, fun K => ?_⟩
  by_cases hQK : Q ≤ K
  · have hsplit : ∀ f : ℕ → ℝ, ∑ t ∈ range (K + 1), f t =
        ∑ t ∈ range (Q + 1), f t + ∑ t ∈ Ioc Q K, f t := by
      intro f
      have hu : range (K + 1) = range (Q + 1) ∪ Ioc Q K := by
        ext t; simp only [mem_union, mem_range, mem_Ioc]; omega
      have hd : Disjoint (range (Q + 1)) (Ioc Q K) := disjoint_left.2 fun t h1 h2 => by
        rw [mem_range] at h1; rw [mem_Ioc] at h2; omega
      rw [hu, sum_union hd]
    have htail : ∑ t ∈ Ioc Q K, c t < δ / 2 := by
      have h1 := hsplit c
      have h2 : S (K + 1) ≤ ⨆ T, S T := le_ciSup hbdd (K + 1)
      have h3 : S (K + 1) = ∑ t ∈ range (K + 1), c t := rfl
      have h4 : S (Q + 1) = ∑ t ∈ range (Q + 1), c t := rfl
      linarith
    have hconv : Tendsto (fun m => ∑ t ∈ Ioc Q K, a (φ m) t) atTop (𝓝 (∑ t ∈ Ioc Q K, c t)) :=
      tendsto_finset_sum _ fun t _ => hlimt t
    obtain ⟨m0, hm0⟩ := eventually_atTop.1
      (hconv.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ / 2)))
    refine ⟨m0, fun m hm => ?_⟩
    have h := hm0 m hm
    rw [Real.dist_eq] at h
    have := abs_lt.1 h
    linarith
  · refine ⟨0, fun m _ => ?_⟩
    rw [Finset.Ioc_eq_empty_of_le (show K ≤ Q by omega), sum_empty]
    exact hδ.le

end

end Halving.Segments
