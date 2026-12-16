module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# §3.3: numerical facts for the order of the constants

The exceptional weights of §3.3 are `O(ω/α)`, `O_λ(B⁻⁷)`, `O(ε₀ + 2^{-c/2})` and `O(B / K)`
relative to `W_* K`; each can be made small in the order of choices of the proof.
-/

@[expose] public section

namespace Halving.Likelihood

/-- `27 C / B^7` is eventually below any `η > 0`. -/
theorem B_pow_tail (Cst η : ℝ) (hη : 0 < η) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → 27 * Cst / (B:ℝ) ^ 7 ≤ η := by
  refine ⟨⌈|27 * Cst| / η⌉₊ + 1, fun B hB => ?_⟩
  have hB' : |27 * Cst| / η + 1 ≤ (B:ℝ) := by
    have h1 : |27 * Cst| / η ≤ (⌈|27 * Cst| / η⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈|27 * Cst| / η⌉₊ + 1 : ℕ) : ℝ) ≤ (B:ℝ) := by exact_mod_cast hB
    push_cast at h2
    linarith
  have hnn : 0 ≤ |27 * Cst| / η := by positivity
  have hB1 : (1:ℝ) ≤ B := by linarith
  have hBpos : (0:ℝ) < B := by linarith
  have h7 : (0:ℝ) < (B:ℝ) ^ 7 := by positivity
  have hle : (B:ℝ) ≤ (B:ℝ) ^ 7 := le_self_pow₀ hB1 (by norm_num)
  have h3 : |27 * Cst| ≤ B * η := (div_le_iff₀ hη).mp (by linarith)
  calc 27 * Cst / (B:ℝ) ^ 7 ≤ |27 * Cst| / (B:ℝ) ^ 7 :=
        div_le_div_of_nonneg_right (le_abs_self _) h7.le
    _ ≤ |27 * Cst| / (B:ℝ) := div_le_div_of_nonneg_left (abs_nonneg _) hBpos hle
    _ ≤ η := by
        rw [div_le_iff₀ hBpos]
        linarith

/-- `2^{-c/2}` is eventually below any `η > 0`. -/
theorem two_pow_half_tail (η : ℝ) (hη : 0 < η) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → (2:ℝ) ^ (-(c:ℝ) / 2) ≤ η := by
  have hpos : (0:ℝ) < 1 / η := by positivity
  refine ⟨⌈2 * Real.logb 2 (1 / η)⌉₊, fun c hc => ?_⟩
  have h1 : 2 * Real.logb 2 (1 / η) ≤ (c:ℝ) := by
    have h2 : (⌈2 * Real.logb 2 (1 / η)⌉₊ : ℝ) ≤ (c:ℝ) := by exact_mod_cast hc
    exact (Nat.le_ceil _).trans h2
  have h3 : Real.logb 2 (1 / η) ≤ (c:ℝ) / 2 := by linarith
  have h4 : 1 / η ≤ (2:ℝ) ^ ((c:ℝ) / 2) :=
    (Real.logb_le_iff_le_rpow (by norm_num) hpos).mp h3
  have hy : (0:ℝ) < (2:ℝ) ^ ((c:ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h5 : 1 ≤ (2:ℝ) ^ ((c:ℝ) / 2) * η := (div_le_iff₀ hη).mp h4
  rw [neg_div, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_eq_one_div, div_le_iff₀ hy]
  linarith

/-- `B / K` is eventually below any `η > 0`. -/
theorem B_div_K_tail (B η : ℝ) (hη : 0 < η) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K → B / K ≤ η := by
  have hnn : 0 ≤ |B| / η := by positivity
  refine ⟨|B| / η + 1, by linarith, fun K hK => ?_⟩
  have hKpos : 0 < K := by linarith
  have h3 : |B| ≤ K * η := (div_le_iff₀ hη).mp (by linarith)
  calc B / K ≤ |B| / K := div_le_div_of_nonneg_right (le_abs_self _) hKpos.le
    _ ≤ η := by
        rw [div_le_iff₀ hKpos]
        linarith

end Halving.Likelihood
