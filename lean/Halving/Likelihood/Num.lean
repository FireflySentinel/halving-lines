module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# §3.3, Proposition 6.2: numerical facts

* `ratioBound B u` is the right side of Lemma 3.4 (ii) for one pair `(k, i)`: `2^{-u} (1 + B ln 2)`.
* `entropy_term_le`, `entropy_sum_le`: `∑_V m_V (1 + ln(M/m_V)) ≤ M (1 + B ln 2)` over at most `2^B` values.
* With `u = 10 log₂ B` it is `O(B⁻⁹)`; counted over the at most `Cl K` major positions of a segment
  and the `B` possible ends it is `O_λ(B⁻⁷ K)`.
* The number of `W_j`-cells of width `2^{c-n-j}` in a horizontal subcell of `Q_j` is at most
  `C_A = A + 3`.
* `Cst · 2^{-ε₁ K} → 0` as `K → ∞` (the discarded weight in Proposition 6.2 is `o_K(1) W_*`).
-/

@[expose] public section

namespace Halving.Likelihood

/-- The right side of Lemma 3.4 (ii) for one pair `(k, i)`: `2^{-u} (1 + B ln 2)`. -/
noncomputable def ratioBound (B : ℕ) (u : ℝ) : ℝ :=
  (2:ℝ) ^ (-u) * (1 + (B:ℝ) * Real.log 2)

theorem ratioBound_nonneg (B : ℕ) (u : ℝ) : 0 ≤ ratioBound B u := by
  unfold ratioBound
  have h1 : (0:ℝ) ≤ (2:ℝ) ^ (-u) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have h2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  exact mul_nonneg h1 (by have := Nat.cast_nonneg (α := ℝ) B; nlinarith)

/-- One term of the entropy sum: `m (1 + ln(M/m)) ≤ m ln N + M/N` for `0 ≤ m ≤ M`, `N > 0`. -/
theorem entropy_term_le (m M N : ℝ) (hm : 0 ≤ m) (hmM : m ≤ M) (hN : 0 < N) :
    m * (1 + Real.log (M / m)) ≤ m * Real.log N + M / N := by
  rcases hm.eq_or_lt with h0 | hpos
  · have hM : 0 ≤ M := hm.trans hmM
    rw [← h0]
    simp only [zero_mul, zero_add]
    exact div_nonneg hM hN.le
  · have hM : 0 < M := hpos.trans_le hmM
    have hx : 0 < M / (m * N) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hx
    have h2 : Real.log (M / m) = Real.log (M / (m * N)) + Real.log N := by
      rw [← Real.log_mul hx.ne' hN.ne']
      congr 1
      field_simp
    have h3 : m * (M / (m * N)) = M / N := by field_simp
    have h4 : m * Real.log (M / (m * N)) ≤ m * (M / (m * N) - 1) :=
      mul_le_mul_of_nonneg_left h1 hpos.le
    rw [h2]
    nlinarith [h3, h4]

/-- `∑_V m_V (1 + ln(M/m_V)) ≤ M (1 + B ln 2)` over at most `2^B` values with `∑_V m_V ≤ M`. -/
theorem entropy_sum_le {κ : Type*} (T : Finset κ) (m : κ → ℝ) (M : ℝ) (B : ℕ)
    (hm : ∀ v ∈ T, 0 ≤ m v) (hmM : ∀ v ∈ T, m v ≤ M) (hsum : ∑ v ∈ T, m v ≤ M)
    (hT : T.card ≤ 2 ^ B) :
    ∑ v ∈ T, m v * (1 + Real.log (M / m v)) ≤ M * (1 + (B:ℝ) * Real.log 2) := by
  have hN : (0:ℝ) < (2:ℝ) ^ B := by positivity
  have hlog : Real.log ((2:ℝ) ^ B) = (B:ℝ) * Real.log 2 := by simp [Real.log_pow]
  have hM : 0 ≤ M := (Finset.sum_nonneg hm).trans hsum
  have h1 : ∀ v ∈ T, m v * (1 + Real.log (M / m v)) ≤
      m v * ((B:ℝ) * Real.log 2) + M / (2:ℝ) ^ B := by
    intro v hv
    have := entropy_term_le (m v) M ((2:ℝ) ^ B) (hm v hv) (hmM v hv) hN
    rwa [hlog] at this
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at h2
  have hc : (T.card:ℝ) ≤ (2:ℝ) ^ B := by exact_mod_cast hT
  have h3 : (T.card:ℝ) * (M / (2:ℝ) ^ B) ≤ M := by
    calc (T.card:ℝ) * (M / (2:ℝ) ^ B) ≤ (2:ℝ) ^ B * (M / (2:ℝ) ^ B) :=
          mul_le_mul_of_nonneg_right hc (div_nonneg hM hN.le)
      _ = M := by field_simp
  have hB : 0 ≤ (B:ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg B) (Real.log_pos (by norm_num)).le
  have h4 : (∑ v ∈ T, m v) * ((B:ℝ) * Real.log 2) ≤ M * ((B:ℝ) * Real.log 2) :=
    mul_le_mul_of_nonneg_right hsum hB
  nlinarith [h2, h3, h4]

/-- Lemma 3.4 with `u = 10 log₂ B`. -/
theorem ratioBound_tenLog_le (B : ℕ) (hB : 1 ≤ B) :
    ratioBound B (10 * Real.logb 2 B) ≤ 27 / (B:ℝ) ^ 9 := by
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0:ℝ) < B := by linarith
  have hB0 : (B:ℝ) ≠ 0 := hBpos.ne'
  have hpow : (2:ℝ) ^ (-(10 * Real.logb 2 B)) = 1 / (B:ℝ) ^ 10 := by
    have h : (2:ℝ) ^ (10 * Real.logb 2 B) = (B:ℝ) ^ 10 := by
      rw [show 10 * Real.logb 2 B = Real.logb 2 B * 10 from mul_comm _ _,
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hBpos]
      exact_mod_cast Real.rpow_natCast (B:ℝ) 10
    rw [Real.rpow_neg (by norm_num), h, one_div]
  unfold ratioBound
  rw [hpow]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlog2' : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hnum : 1 + (B:ℝ) * Real.log 2 ≤ 27 * B := by nlinarith
  have e : 27 / (B:ℝ) ^ 9 = (27 * B) / (B:ℝ) ^ 10 := by
    field_simp
  rw [e, one_div, inv_mul_eq_div]
  gcongr

/-- Counting over at most `Cl K` major positions and `B` ends per segment. -/
theorem ratio_segment_count (Cl K : ℝ) (hCl : 0 ≤ Cl) (hK : 0 ≤ K) (B : ℕ) (hB : 1 ≤ B) :
    (Cl * K * B) * ratioBound B (10 * Real.logb 2 B) ≤ 27 * Cl * K / (B:ℝ) ^ 7 := by
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0:ℝ) < B := by linarith
  have hr := ratioBound_tenLog_le B hB
  have hnn : 0 ≤ Cl * K * B := by positivity
  have h7 : (0:ℝ) < (B:ℝ) ^ 7 := by positivity
  calc (Cl * K * B) * ratioBound B (10 * Real.logb 2 B)
      ≤ (Cl * K * B) * (27 / (B:ℝ) ^ 9) := mul_le_mul_of_nonneg_left hr hnn
    _ = 27 * Cl * K / (B:ℝ) ^ 8 := by field_simp
    _ ≤ 27 * Cl * K / (B:ℝ) ^ 7 := by
        apply div_le_div_of_nonneg_left (by positivity) h7
        exact pow_le_pow_right₀ hB1 (by norm_num)

theorem tenLog_nonneg (B : ℕ) (hB : 1 ≤ B) : 0 ≤ 10 * Real.logb 2 B := by
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have := Real.logb_nonneg (b := 2) (by norm_num) hB1
  positivity

/-- Ratio of the range length `(A+1) 2^{-n-j}` to the cell width `2^{c-n-j}`. -/
theorem grid_ratio_eq (A c n j : ℝ) :
    (A + 1) * (2:ℝ) ^ (-(n + j)) / (2:ℝ) ^ (c - n - j) = (A + 1) * (2:ℝ) ^ (-c) := by
  have h1 : (2:ℝ) ^ (c - n - j) = (2:ℝ) ^ c * (2:ℝ) ^ (-(n + j)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have h2 : (0:ℝ) < (2:ℝ) ^ (-(n + j)) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (0:ℝ) < (2:ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) _
  rw [h1, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) c]
  field_simp

theorem grid_count_num (A c : ℝ) (hA : 0 ≤ A) (hc : 0 ≤ c) :
    (A + 1) * (2:ℝ) ^ (-c) + 2 ≤ A + 3 := by
  have h : (2:ℝ) ^ (-c) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  nlinarith

/-- `Cst · 2^{-ε₁ K}` is eventually below any `η > 0`. -/
theorem exp_tail_small (Cst ε₁ η : ℝ) (hε₁ : 0 < ε₁) (hη : 0 < η) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → Cst * (2:ℝ) ^ (-(ε₁ * K)) ≤ η := by
  refine ⟨Real.logb 2 (|Cst| / η + 1) / ε₁, fun K hK => ?_⟩
  have hpos : (0:ℝ) < |Cst| / η + 1 := by positivity
  have h1 : Real.logb 2 (|Cst| / η + 1) ≤ ε₁ * K := by
    have := (div_le_iff₀ hε₁).mp hK
    linarith
  have h2 : |Cst| / η + 1 ≤ (2:ℝ) ^ (ε₁ * K) :=
    (Real.logb_le_iff_le_rpow (by norm_num) hpos).mp h1
  have hy : (0:ℝ) < (2:ℝ) ^ (ε₁ * K) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have h3 : |Cst| ≤ η * (2:ℝ) ^ (ε₁ * K) := by
    have : |Cst| / η ≤ (2:ℝ) ^ (ε₁ * K) := by linarith
    rwa [div_le_iff₀ hη, mul_comm] at this
  calc Cst * ((2:ℝ) ^ (ε₁ * K))⁻¹ ≤ |Cst| * ((2:ℝ) ^ (ε₁ * K))⁻¹ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.mpr hy.le)
    _ ≤ η := by
        rw [← div_eq_mul_inv, div_le_iff₀ hy]
        exact h3

end Halving.Likelihood
