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

@[expose] public section

namespace Halving.MutualInfo

open Finset Real

/-- **Lemma 3.3, relative size.**  For every `ε₂ > 0`: first `R` large, then `K` large, and the
weighted number of positions where a term of (3.7) exceeds `χ`, summed over at most `C₇ 𝒩`
segments (each bounded by `lemma3_3_count` with `c = 2C/Z + 1/ln 2`, `L = B + r`), is at most
`ε₂ W_* K` with `W_* = D̄ 𝒩`. -/
theorem lemma3_3_relative {C C7 C13 δ χ ε₂ : ℝ} (hC : 0 ≤ C) (hC7 : 0 ≤ C7) (hC13 : 0 ≤ C13)
    (hδ : 0 < δ) (hχ : 0 < χ) (hε₂ : 0 < ε₂) (B r : ℕ) (hr : 1 ≤ r) :
    ∃ R₀ : ℕ, 0 < R₀ ∧ ∀ R : ℕ, R₀ ≤ R → ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K → 1 ≤ K →
      ∀ N : ℝ, 0 ≤ N →
      C7 * N * ((2 * C / Zsc (δ * K) R + 1 / log 2) / χ *
        (((B + r : ℕ) : ℝ) * (r * (C13 * K) + 2 ^ (r + 1) / log 2) + ((B + r : ℕ) : ℝ) * r * K)) ≤
      ε₂ * (Dbar (δ * K) R * N) * K := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  set Cs : ℝ := (2 * C + 1 / log 2) * ((B : ℝ) + r) * r * (C13 + 2 ^ ((r : ℝ) + 1) / log 2 + 1)
    with hCs
  have hCs0 : 0 ≤ Cs := by
    rw [hCs]; have : 0 ≤ 1 / log 2 := (one_div_pos.2 hl2).le
    positivity
  obtain ⟨R₀, hR₀, hR⟩ := choose_R_K (M := C7 * Cs) hδ (mul_nonneg hC7 hCs0) hχ hε₂
  refine ⟨R₀, hR₀, fun R hRR => ?_⟩
  obtain ⟨K₀, hK₀, hK⟩ := hR R hRR
  refine ⟨K₀, hK₀, fun K hKK hK1 N hN => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le hR₀ hRR
  have ha : 0 < δ * K := mul_pos hδ (by linarith)
  have hZ := Zsc_pos ha hR0
  have hDb := Dbar_pos ha hR0
  have hrr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hseg := segment_const (C := C) (Z := Zsc (δ * K) R) (B := (B : ℝ)) (r := (r : ℝ))
    (C13 := C13) (K := K) hC hZ (Nat.cast_nonneg B) (Nat.cast_nonneg r) hC13 hK1
  have hX : ((B + r : ℕ) : ℝ) * (r * (C13 * K) + 2 ^ (r + 1) / log 2) +
      ((B + r : ℕ) : ℝ) * r * K ≤
      ((B : ℝ) + r) * ((r : ℝ) * (C13 * K + 2 ^ ((r : ℝ) + 1) / log 2) + (r : ℝ) * K) := by
    push_cast
    have hp : (2:ℝ) ^ ((r : ℝ) + 1) = 2 ^ (r + 1) := by
      rw [← Real.rpow_natCast]; push_cast; ring_nf
    rw [hp]
    have h2 : 0 ≤ (2:ℝ) ^ (r + 1) / log 2 := div_nonneg (by positivity) hl2.le
    have hB : 0 ≤ (B : ℝ) + r := by positivity
    have : (r : ℝ) * (C13 * K) + 2 ^ (r + 1) / log 2 ≤ (r : ℝ) * (C13 * K + 2 ^ (r + 1) / log 2) := by
      nlinarith
    nlinarith
  have hc0 : 0 ≤ 2 * C / Zsc (δ * K) R + 1 / log 2 :=
    add_nonneg (div_nonneg (by linarith) hZ.le) (one_div_pos.2 hl2).le
  have hseg' : (2 * C / Zsc (δ * K) R + 1 / log 2) *
      (((B + r : ℕ) : ℝ) * (r * (C13 * K) + 2 ^ (r + 1) / log 2) + ((B + r : ℕ) : ℝ) * r * K) ≤
      Cs * (1 + 1 / Zsc (δ * K) R) * K := by
    refine le_trans (mul_le_mul_of_nonneg_left hX hc0) ?_
    have hp : (2:ℝ) ^ ((r : ℝ) + 1) = 2 ^ ((r : ℝ) + 1) := rfl
    simpa [hCs] using hseg
  have htot := total_rel (C7 := C7) (Cs := Cs) (χ := χ) (Z := Zsc (δ * K) R)
    (Db := Dbar (δ * K) R) (R := (R : ℝ)) (N := N) (K := K) hχ hZ hDb (by exact_mod_cast hR0)
    (inv_Zsc_mul_Dbar ha hR0)
  have hsmall := hK K hKK
  have hfac : (C7 * Cs / χ) * (1 / Dbar (δ * K) R + 1 / R) ≤ ε₂ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hχ]; linarith
  have hDNK : 0 ≤ Dbar (δ * K) R * N * K := by
    have : 0 ≤ K := by linarith
    positivity
  calc C7 * N * ((2 * C / Zsc (δ * K) R + 1 / log 2) / χ *
        (((B + r : ℕ) : ℝ) * (r * (C13 * K) + 2 ^ (r + 1) / log 2) + ((B + r : ℕ) : ℝ) * r * K))
      = C7 * N * ((2 * C / Zsc (δ * K) R + 1 / log 2) *
        (((B + r : ℕ) : ℝ) * (r * (C13 * K) + 2 ^ (r + 1) / log 2) + ((B + r : ℕ) : ℝ) * r * K)) / χ :=
        by ring
    _ ≤ C7 * N * (Cs * (1 + 1 / Zsc (δ * K) R) * K) / χ := by
        refine div_le_div_of_nonneg_right ?_ hχ.le
        exact mul_le_mul_of_nonneg_left hseg' (mul_nonneg hC7 hN)
    _ = (C7 * Cs / χ) * (1 / Dbar (δ * K) R + 1 / R) * (Dbar (δ * K) R * N * K) := htot
    _ ≤ ε₂ * (Dbar (δ * K) R * N * K) := mul_le_mul_of_nonneg_right hfac hDNK
    _ = ε₂ * (Dbar (δ * K) R * N) * K := by ring

end Halving.MutualInfo
