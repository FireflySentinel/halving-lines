module

public import Halving.LowerBound.Info
public import Halving.LowerBound.Lemma5_3
public import Halving.LowerBound.Leaves

/-!
# Lemma 5.3, §6.4 of the paper (the cost of the spatial refinement, the leaves above C D,
the required horizontal branching)

This file collects (6.1), (6.3), (6.10), the lower bound for `ℋ` in the proof of Theorem 2.2 and the
telescoping of the costs along a path.
The per-segment arguments are in Halving.LowerBound.Lemma5_3 ((5.5), (6.1), Lemma 5.3) and Halving.LowerBound.Leaves ((6.8)).
-/

@[expose] public section

namespace Halving.LowerBound

open Finset Real

/-! ### Telescoping along a path -/

/-- -log₂ r_f ≥ Σ_k log₂ (r_k / r_{k+1}) when r₀ ≤ 1 (add the log-ratios along the path, starting from r ≤ 1). -/
theorem telescope_cost (r : ℕ → ℝ) (n : ℕ) (hr : ∀ k ≤ n, 0 < r k) (h0 : r 0 ≤ 1) :
    ∑ k ∈ range n, logb 2 (r k / r (k + 1)) ≤ -logb 2 (r n) := by
  have e : ∑ k ∈ range n, logb 2 (r k / r (k + 1)) = logb 2 (r 0) - logb 2 (r n) := by
    rw [← sum_range_sub' (fun k => logb 2 (r k)) n]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [logb_div (hr k (by omega)).ne' (hr (k + 1) (by omega)).ne']
  rw [e]
  have : logb 2 (r 0) ≤ 0 := logb_nonpos (by norm_num) (hr 0 (Nat.zero_le _)).le h0
  linarith

/-! ### (6.3) -/

/-- (6.3): from the basic estimate d_q E t + E v - e_B ≤ E[-log r_f] ≤ d E(t+v+z) + e_{6.2},
E t ≤ L, (6.1) and 𝒟 ≤ C₇ W_*:
  E(v + z) ≤ C₁₁ (C W_* + (d - d_q) L + e_{6.1} + e_B + e_{6.2}),  C₁₁ = (1 + 2/(1-d)) (1 + 2 C₇). -/
theorem eq6_3 (d dq C C7 W L Et Ev Ez M Dd Erf eB e6_2 e6_1 : ℝ) (hd1 : d < 1)
    (hdq : dq ≤ d) (hC : 1 ≤ C) (hC7 : 0 ≤ C7) (hW : 0 ≤ W) (hEt0 : 0 ≤ Et) (hEt : Et ≤ L)
    (hEz0 : 0 ≤ Ez) (heB : 0 ≤ eB) (he6_2 : 0 ≤ e6_2) (he6_1 : 0 ≤ e6_1)
    (hlow : dq * Et + Ev - eB ≤ Erf) (hup : Erf ≤ d * (Et + Ev + Ez) + e6_2)
    (h26 : Ez ≤ M + Dd + e6_1) (hM : M ≤ C * C7 * W) (hDd : Dd ≤ C7 * W) :
    Ev + Ez ≤ (1 + 2 / (1 - d)) * (1 + 2 * C7) *
      (C * W + (d - dq) * L + e6_1 + eB + e6_2) := by
  have hβ : 0 < 1 - d := by linarith
  set Y := C * W + (d - dq) * L + e6_1 + eB + e6_2 with hY
  have hCW : W ≤ C * W := by nlinarith
  have hdL : 0 ≤ (d - dq) * L := mul_nonneg (by linarith) (by linarith)
  have hY0 : 0 ≤ Y := by nlinarith
  have hC7W : C7 * W ≤ C7 * (C * W) := mul_le_mul_of_nonneg_left hCW hC7
  have hMe : C * C7 * W = C7 * (C * W) := by ring
  have hEz : Ez ≤ (1 + 2 * C7) * Y := by
    have : C7 * (C * W) ≤ C7 * Y := mul_le_mul_of_nonneg_left (by linarith) hC7
    nlinarith
  have hdEz : d * Ez ≤ Ez := by nlinarith
  have hdt : (d - dq) * Et ≤ (d - dq) * L := mul_le_mul_of_nonneg_left hEt (by linarith)
  have hC7Y : 0 ≤ C7 * Y := mul_nonneg hC7 hY0
  have hβv : (1 - d) * Ev ≤ 2 * (1 + 2 * C7) * Y := by nlinarith
  have hv : Ev ≤ 2 / (1 - d) * ((1 + 2 * C7) * Y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]; linarith
  have e : (1 + 2 / (1 - d)) * (1 + 2 * C7) * Y = 2 / (1 - d) * ((1 + 2 * C7) * Y)
      + (1 + 2 * C7) * Y := by ring
  rw [e]; linarith

/-! ### (6.10) and the lower bound for `ℋ` (proof of Theorem 2.2): the required horizontal branching -/

/-- (6.10).  The costs of the three kinds of steps add up along the path to at most
E[-log r_f] (telescope_cost); (6.2) bounds E[-log r_f] by d E ℓ; (6.1), Lemma 5.3, (6.8) and the
vertical bound (5.4) (eq5_4_vert) give
  ℋ ≥ (1 - d) ℳ + (c₁₀ C - d) 𝒟 + β E v - (d - d_q) E t - err. -/
theorem eq6_10 (d dq c10 C Et Ev Ez M Hh Dd Erf Ang Vert Space e6_2 e6_1 e5_3 e6_8 e5_4 : ℝ)
    (hd : 0 ≤ d)
    (htele : Ang + Vert + Space ≤ Erf)
    (h24 : Erf ≤ d * (Et + Ev + Ez) + e6_2)
    (h26 : Ez ≤ M + Dd + e6_1)
    (h27 : M - Hh - e5_3 ≤ Space)
    (h28 : dq * Et + c10 * C * Dd - e6_8 ≤ Ang)
    (h13 : Ev - e5_4 ≤ Vert) :
    (1 - d) * M + (c10 * C - d) * Dd + (1 - d) * Ev - (d - dq) * Et
        - (e6_2 + d * e6_1 + e5_3 + e6_8 + e5_4) ≤ Hh := by
  have := mul_le_mul_of_nonneg_left h26 hd
  nlinarith

/-- The lower bound `ℋ ≥ h_* W_*` in the proof of Theorem 2.2: with c₁₀ C - d ≥ 1, ℳ + 𝒟 ≥ g₀ W_* - e_g, E t ≤ L, (d - d_q) L ≤ η₁ W_*,
err ≤ η₂ W_* and β e_g + (η₁ + η₂) W_* ≤ β g₀ W_* / 2, we get ℋ ≥ h_* W_* with h_* = β g₀ / 2. -/
theorem thm2_2_lower (d dq c10 C g0 W L Et Ev M Hh Dd err eg η1 η2 : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hdq : dq ≤ d)
    (h31 : (1 - d) * M + (c10 * C - d) * Dd + (1 - d) * Ev - (d - dq) * Et - err ≤ Hh)
    (hC : 1 ≤ c10 * C - d) (hD0 : 0 ≤ Dd) (hEv : 0 ≤ Ev) (hEt : Et ≤ L)
    (hMD : g0 * W - eg ≤ M + Dd)
    (hq : (d - dq) * L ≤ η1 * W) (herr : err ≤ η2 * W)
    (hsmall : (1 - d) * eg + (η1 + η2) * W ≤ (1 - d) * g0 / 2 * W) :
    (1 - d) * g0 / 2 * W ≤ Hh := by
  have hβ : 0 < 1 - d := by linarith
  have h1 : (1 - d) * Dd ≤ (c10 * C - d) * Dd := mul_le_mul_of_nonneg_right (by linarith) hD0
  have h2 : (d - dq) * Et ≤ (d - dq) * L := mul_le_mul_of_nonneg_left hEt (by linarith)
  have h3 : 0 ≤ (1 - d) * Ev := mul_nonneg hβ.le hEv
  have h4 : (1 - d) * (g0 * W - eg) ≤ (1 - d) * (M + Dd) := mul_le_mul_of_nonneg_left hMD hβ.le
  nlinarith

end Halving.LowerBound
