module

public import Halving.Likelihood.Prob
public import Halving.Likelihood.Num
public import Halving.Likelihood.NumOrder
public import Halving.Likelihood.Ratio
public import Halving.Likelihood.Separation
public import Halving.Likelihood.Count
public import Halving.Likelihood.Shift
public import Halving.Likelihood.SegmentEnd

/-!
# §3.3, Proposition 6.2: angle separation and likelihood ratio; the end-of-segment information bound

The flag distribution of a segment is a finite weight function `μ`; partitions are label
functions.  Results from other sections enter as explicit hypotheses.

§3.3
* angle separation at all levels: `mass_sepExc_le` (one prefix), `sep_all_levels` (Lemma 3.2's
  separation hypothesis off the exception), `sep_exceptions_per_segment`
  (`2^{r₀} K ω / α` per segment);
* Lemma 3.4 (ii) (maximal inequality for `p^* = max_j p_j`, integration over
  `0 < t < 1`, `∑_V m_V (1 + ln(1/m_V)) ≤ 1 + B ln 2`): `mass_ratioExc_le_of_vals` (one prefix),
  `mass_ratioExc_le`; per segment with `u = 10 log B`: `ratio_exceptions_per_segment`
  (`27 C_λ K / B⁷`);
* Lemma 3.4: `info_of_not_ratioExc`; chain rule and the good-position bound: `info_chain`,
  `pv_le_of_sep`, `info_chain_ge`;
* (3.13): `eq3_13` (from (3.12)), `eq3_13_noMajor`;
* interior conditions under random shifts: `volume_near_grid_le`; pairing in the same
  `H, T`: `same_cell`; separated fine horizontal cells: `fine_cells_sep`; the first `B`
  positions: `card_goods_lt_le`; the Markov step: `markov_weight`; orders of the constants:
  `B_pow_tail`, `two_pow_half_tail`, `B_div_K_tail`.

Proposition 6.2
* `card_W_cells` via `W_range`, `card_grid_cells_le`, `CA_bound`; `mass_small_classes`;
  `path_trunc_sum`, `info_le_of_sub`, `discard_weight_le`, `exp_tail_small`; the end-of-segment bound: `prop6_2_end`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Halving.Likelihood

open Finset

variable {Ω : Type*} [Fintype Ω]

open Classical in
/-- Angle-separation exceptions summed over the main positions of a segment.  Position `i ∈ I`
has its own partitions `g i j` (given `S_i`, the tree `(X_j, T)`) refined by `gF i` (given
`P, S_i`), its `2^{r₀}` candidate cells, and the event `Pos i` that the path has main position
`i` (determined by the prefix, so by `g i 0`).  At most `K` main positions per path and
segment. -/
theorem sep_exceptions_per_segment {ι γ δ : Type*} (I : Finset ι) {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (g : ι → ℕ → Ω → γ) (hnest : ∀ i j, Meas (g i (j+1)) (g i j))
    (gF : ι → Ω → δ) (N : ι → ℕ) (hF : ∀ i, ∀ j ≤ N i, Meas (gF i) (g i j)) (r₀ : ℕ)
    (cand : ι → Fin (2 ^ r₀) → Ω → Prop) {α ω₀ K : ℝ} (hα : 0 < α) (hω₀ : 0 ≤ ω₀)
    (Pos : ι → Ω → Prop) (hPos : ∀ i, Meas (g i 0) (Pos i))
    (hK : ∀ ω, ((I.filter (fun i => Pos i ω)).card : ℝ) ≤ K) :
    ∑ i ∈ I, mass μ (fun ω => Pos i ω ∧ SepExc μ (g i) (gF i) (N i) (2 ^ r₀) (cand i) α ω₀ ω)
      ≤ (2:ℝ) ^ r₀ * K * (ω₀ / α) * mass μ (fun _ => True) := by
  have hb : (0:ℝ) ≤ (2:ℝ) ^ r₀ * (ω₀ / α) := by positivity
  have := sum_mass_le_count I hμ Pos
    (fun i ω => SepExc μ (g i) (gF i) (N i) (2 ^ r₀) (cand i) α ω₀ ω) hb
    (fun i _ => by
      have h := mass_sepExc_restrict_le hμ (g i) (hnest i) (gF i) (N i) (hF i) (2 ^ r₀)
        (cand i) hα hω₀ (hPos i)
      push_cast at h
      exact h) hK
  calc _ ≤ (2:ℝ) ^ r₀ * (ω₀ / α) * K * mass μ (fun _ => True) := this
    _ = (2:ℝ) ^ r₀ * K * (ω₀ / α) * mass μ (fun _ => True) := by ring

open Classical in
/-- Lemma 3.4 summed over the pairs (major position `k`, end `i ∈ (k, k + B]`) of a segment, with
`u = 10 log B`.  Pair `p ∈ I` has `s p = S_i`, partitions `g p j` (given `S_k`, the `G`-cells)
refined by `gF p` (given `P, S_k`), at most `2^B` values of `S_i` per `g p 0`-atom (given `S_k`), and the event
`Pos p` (determined by `g p 0`).  At most `Cl K` major positions per path and segment, so
at most `C_λ K B` pairs. -/
theorem ratio_exceptions_per_segment {ι γ δ κ : Type*} (I : Finset ι) {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (s : ι → Ω → κ) (g : ι → ℕ → Ω → γ)
    (hnest : ∀ p j, Meas (g p (j+1)) (g p j)) (gF : ι → Ω → δ) (N : ι → ℕ)
    (hF : ∀ p, ∀ j ≤ N p, Meas (gF p) (g p j)) (B : ℕ) (hB : 1 ≤ B)
    (hvals : ∀ p ω, ∃ T : Finset κ, T.card ≤ 2 ^ B ∧
      ∀ x, g p 0 x = g p 0 ω → μ x ≠ 0 → s p x ∈ T)
    (Pos : ι → Ω → Prop) (hPos : ∀ p, Meas (g p 0) (Pos p)) {Cl K : ℝ} (hCl : 0 ≤ Cl)
    (hK0 : 0 ≤ K) (hK : ∀ ω, ((I.filter (fun p => Pos p ω)).card : ℝ) ≤ Cl * K * B) :
    ∑ p ∈ I, mass μ (fun ω => Pos p ω ∧
        RatioExc μ (s p) (g p) (gF p) (N p) (10 * Real.logb 2 B) ω)
      ≤ 27 * Cl * K / (B:ℝ) ^ 7 * mass μ (fun _ => True) := by
  have := sum_mass_le_count I hμ Pos
    (fun p ω => RatioExc μ (s p) (g p) (gF p) (N p) (10 * Real.logb 2 B) ω)
    (ratioBound_nonneg B _)
    (fun p _ => mass_ratioExc_restrict_le hμ (s p) (g p) (hnest p) (gF p) (N p) (hF p) B
      (hvals p) _ (hPos p)) hK
  refine le_trans this ?_
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg hμ _)
  have := ratio_segment_count Cl K hCl hK0 B hB
  linarith

end Halving.Likelihood
