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

@[expose] public section

namespace Halving
namespace Rectangles

open Filter Topology

/-- **The parameter choice of §6.2.**  Fix `η > 0`.  If `Z_c ≤ z₀L` (from the bound for `z` in the proof of Lemma 6.1),
`n(log₂ C_q/q + log₂ C_v + log₂ C₈) ≤ e_{6.4}L` (number of segments `O(𝒩)`), `E₁₁ ≤ γL`, and the
fixed constants satisfy `3η + z₀ ≤ Δ/4` and
`(d - 1/q) + d(z₀ + η) + γ + e_{6.4} + (1 + 1/q)η ≤ βΔ/4`, then `s = x = ηL` satisfy the two
numerical conditions of `path_end`. -/
theorem path_end_conditions (L d q a0 η z0 e6_4 γ Zc E11 G : ℝ) (n : ℕ) (hL : 0 < L)
    (hd0 : 0 ≤ d) (hZc : Zc ≤ z0 * L) (hG : n * G ≤ e6_4 * L) (hE11 : E11 ≤ γ * L)
    (h1 : 3 * η + z0 ≤ (1 - a0) / 4)
    (h2 : (d - 1 / q) + d * (z0 + η) + γ + e6_4 + (1 + 1 / q) * η ≤ (1 - d) * ((1 - a0) / 4)) :
    η * L + 2 * (η * L) + Zc ≤ (1 - a0) * L / 4 ∧
    (d - 1 / q) * L + d * (Zc + η * L) + E11 + (n * G + (1 + 1 / q) * (η * L))
      ≤ (1 - d) * ((1 - a0) * L / 4) := by
  constructor
  · nlinarith
  · have e1 : d * (Zc + η * L) ≤ d * (z0 * L + η * L) :=
      mul_le_mul_of_nonneg_left (by linarith) hd0
    nlinarith

/-- **The error in (6.2) is `o(L)`.**  With `s = x = ηL`, `ℓ_max ≤ C_ℓ L`, `E₁₁ = o(L)` and
`ε₁₇ = o(L)` (from Corollary 4.3), the error `E₁₁ + β C_ℓ L (4·2^{-ηL} + ε₁₇/(ηL))` of `path_end` is
`o(L)` as `L → ∞`. -/
theorem err_eq6_2_isLittleO (L E11 eps17 : ℕ → ℝ) (β Cl η : ℝ) (hη : 0 < η)
    (hL : Tendsto L atTop atTop) (hE : Tendsto (fun m => E11 m / L m) atTop (𝓝 0))
    (h17 : Tendsto (fun m => eps17 m / L m) atTop (𝓝 0)) :
    Tendsto (fun m => (E11 m + β * Cl * L m * (4 * (2 : ℝ) ^ (-(η * L m))
      + eps17 m / (η * L m))) / L m) atTop (𝓝 0) := by
  have hpos : ∀ᶠ m in atTop, 0 < L m := hL.eventually_gt_atTop 0
  have h2 : Tendsto (fun m => (2 : ℝ) ^ (-(η * L m))) atTop (𝓝 0) := by
    have : Tendsto (fun m => η * L m) atTop atTop := Tendsto.const_mul_atTop hη hL
    have h' : Tendsto (fun y : ℝ => (2 : ℝ) ^ (-y)) atTop (𝓝 0) := by
      have := tendsto_rpow_atTop_of_base_lt_one (2⁻¹ : ℝ) (by norm_num) (by norm_num)
      refine this.congr (fun y => ?_)
      rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num)]
    exact h'.comp this
  have hmain : Tendsto (fun m => E11 m / L m + β * Cl * (4 * (2 : ℝ) ^ (-(η * L m))
      + (eps17 m / L m) / η)) atTop (𝓝 0) := by
    have := hE.add (((h2.const_mul 4).add (h17.div_const η)).const_mul (β * Cl))
    simpa using this
  apply hmain.congr'
  filter_upwards [hpos] with m hm
  field_simp

end Rectangles
end Halving
