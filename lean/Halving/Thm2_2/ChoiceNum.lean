import Halving.Thm2_2.Contradiction
import Halving.SlopeTree.Geom

/-!
# Proof of Theorem 2.2: numerical lemmas for the choice of the parameters

Used in `Halving/Thm2_2/ChoiceCases.lean`, `Halving/Thm2_2/ChoiceInst.lean` and `Halving/Thm2_2/Choice.lean`
(`dExp_eq_one_of`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical Filter

namespace Halving
namespace Thm2_2

open Finset Process SlopeTree TreeInput Packing

/-! ## Numerical lemmas -/

theorem exists_pow_small {θ : ℝ} (hθ : 0 < θ) :
    ∃ k : ℕ, 1 ≤ k ∧ 576 * ((k : ℝ) + 1) / 2 ^ k ≤ θ := by
  obtain ⟨n, hn⟩ := exists_nat_div_two_pow_le (show 0 < θ / 576 by positivity)
  refine ⟨n + 1, by omega, ?_⟩
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have e : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
  rw [e]
  have h3 : ((n : ℝ) + 1) / 2 ^ n ≤ θ / 576 := hn
  rw [div_le_iff₀ h2] at h3
  rw [div_le_iff₀ (by positivity)]
  push_cast
  nlinarith

theorem exists_two_pow_small {θ : ℝ} (hθ : 0 < θ) (c : ℝ) : ∃ J : ℕ, c / (2 : ℝ) ^ J ≤ θ := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (c / θ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨J, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hθ] at hJ
  linarith

theorem exists_nat_ge' (c t : ℝ) (ht : 0 < t) : ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K → c ≤ t * K := by
  obtain ⟨K0, hK0⟩ := _root_.exists_nat_ge (c / t)
  refine ⟨K0, fun K hK => ?_⟩
  have : c / t ≤ K := hK0.trans (by exact_mod_cast hK)
  rw [div_le_iff₀ ht] at this
  linarith

theorem rpow_neg_small {θ : ℝ} (hθ : 0 < θ) : ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℝ)) ≤ θ := by
  obtain ⟨k, hk⟩ := exists_two_pow_small hθ 1
  refine ⟨k, ?_⟩
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div]
  exact hk

theorem kgrid_pow {k Jx : ℕ} (hk : 1 ≤ k) {C θ : ℝ} (hC : 0 ≤ C)
    (hu : 576 * ((k : ℝ) + 1) / 2 ^ k ≤ θ) (hv : 32 / (2 : ℝ) ^ Jx ≤ θ) (Jt : ℕ) :
    Choices.Kgrid (1 / 2 ^ k) C Jt (Jt + Jx) ≤ 2 * θ * (1 + C) := by
  have hκ0 : (0 : ℝ) < 1 / 2 ^ k := by positivity
  have h2k : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hκ1 : (1 : ℝ) / 2 ^ k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2k
  have h := Choices.Kgrid_le hκ0 hκ1 hC Jt (Jt + Jx)
  have e1 : Real.logb 2 (1 / (1 / (2 : ℝ) ^ k)) = k := by
    rw [one_div_one_div, ← Real.rpow_natCast, Real.logb_rpow two_pos (by norm_num)]
  have e2 : (32 : ℝ) * 2 ^ Jt / 2 ^ (Jt + Jx) = 32 / 2 ^ Jx := by
    rw [pow_add]; field_simp
  rw [e1, e2] at h
  have e3 : 576 * (1 / (2 : ℝ) ^ k) * (1 + k) = 576 * ((k : ℝ) + 1) / 2 ^ k := by ring
  rw [e3] at h
  calc _ ≤ _ := h
    _ ≤ (θ + θ) * (1 + C) := mul_le_mul_of_nonneg_right (add_le_add hu hv) (by linarith)
    _ = 2 * θ * (1 + C) := by ring

theorem Dbar_eq {δ K : ℝ} (hδK : 0 < δ * K) {R : ℕ} (hR : 1 ≤ R) :
    Rectangles.Dbar (δ * K) R = R * δ / (2 ^ R - 1) * K := by
  unfold Rectangles.Dbar
  rw [Rectangles.Zsc_eq hδK]
  have h2 : (1 : ℝ) < 2 ^ R := one_lt_pow₀ (by norm_num) (by omega)
  have : (2 : ℝ) ^ R - 1 ≠ 0 := by linarith
  field_simp

/-- The term `c n` against `W = ρ L₂` with `n ≤ C_s L₂/K`. -/
theorem lin_n {c n Cs L2 K t ρ : ℝ} (hc : 0 ≤ c) (hn : n ≤ Cs * (L2 / K)) (hK : 0 < K)
    (hL : 0 ≤ L2) (h : c * Cs ≤ t * ρ * K) : c * n ≤ t * (ρ * K * (L2 / K)) := by
  have h1 := mul_le_mul_of_nonneg_left hn hc
  have h2 : c * (Cs * (L2 / K)) = c * Cs * (L2 / K) := by ring
  have h3 := mul_le_mul_of_nonneg_right h (show 0 ≤ L2 / K by positivity)
  have h4 : t * ρ * K * (L2 / K) = t * (ρ * K * (L2 / K)) := by ring
  linarith

/-- The number of segments `n`: every path ends before unit `b_n`, and `n ≤ C_s L₂/K`. -/
theorem exists_n (M : TreeModel) (σ : SegPar) (hm2 : 2 ≤ M.F.m) (hlam0 : 0 < σ.lam0)
    (hlam01 : σ.lam0 < 1) (hK : 1 ≤ σ.K) (hL1 : 1 ≤ M.L2) (hLK : (σ.K : ℝ) ≤ M.L2) :
    ∃ n : ℕ, 1 ≤ n ∧ (∀ g, (pth M σ g).nU ≤ bU σ.o σ.K n) ∧
      (n : ℝ) ≤ (2 / min 1 (-Real.logb 2 (1 - σ.lam0)) + 4) * (M.L2 / σ.K) := by
  set ct := min 1 (-Real.logb 2 (1 - σ.lam0)) with hct
  have hct0 : 0 < ct := lt_min one_pos
    (neg_pos.2 (Real.logb_neg one_lt_two (by linarith) (by linarith)))
  have hKr : (0 : ℝ) < σ.K := by exact_mod_cast hK
  set X := (2 * M.Θ / ct + 2) / σ.K with hX
  have hΘ : M.Θ ≤ M.L2 := by
    show (1 + dExp) / 2 * M.L2 ≤ M.L2
    have := dExp_le_one
    nlinarith [M.L2_nonneg]
  have hΘ0 : 0 ≤ M.Θ := M.Θ_nonneg
  have hX0 : 0 ≤ X := by positivity
  refine ⟨⌈X⌉₊ + 1, by omega, fun g => ?_, ?_⟩
  · have h1 := M.nU_le hm2 (lam := σ.lam) (α := σ.α) (γ := σ.γ) (r := σ.r0) hlam0 hlam01 g
    have h2 : ((pth M σ g).nU : ℝ) ≤ X * σ.K := by
      rw [hX, div_mul_cancel₀ _ hKr.ne']
      exact h1
    have h3 : X * σ.K ≤ (⌈X⌉₊ : ℝ) * σ.K := mul_le_mul_of_nonneg_right (Nat.le_ceil X) hKr.le
    have h4 : (pth M σ g).nU ≤ ⌈X⌉₊ * σ.K := by exact_mod_cast h2.trans h3
    rw [bU_succ]
    calc (pth M σ g).nU ≤ ⌈X⌉₊ * σ.K := h4
      _ ≤ σ.o + 1 + ⌈X⌉₊ * σ.K := by omega
  · have h1 : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ X + 2 := by
      push_cast
      linarith [Nat.ceil_lt_add_one hX0]
    refine h1.trans ?_
    rw [hX]
    have e : (2 / ct + 4) * (M.L2 / σ.K) = (2 * M.L2 / ct + 2 * M.L2 + 2 * M.L2) / σ.K := by
      field_simp; ring
    rw [e]
    have h2 : 2 * M.Θ / ct ≤ 2 * M.L2 / ct := by
      apply div_le_div_of_nonneg_right _ hct0.le; linarith
    have h3 : (2 : ℝ) ≤ 2 * M.L2 / σ.K * 1 := by
      rw [mul_one, le_div_iff₀ hKr]; linarith
    have h4 : (2 * M.Θ / ct + 2) / σ.K + 2 =
        (2 * M.Θ / ct + 2 + 2 * σ.K) / σ.K := by field_simp
    rw [h4]
    apply div_le_div_of_nonneg_right _ hKr.le
    nlinarith

/-- The point masses (hypothesis `hpt` of Theorem 2.2): `c ≥ m^8`. -/
theorem hpt0_of (M : TreeModel) (hm2 : 2 ≤ M.F.m) (hN : M.F.m ^ 10 ≤ M.N)
    (hb : (M.F.m : ℝ) ^ (-(dExp + 1)) ≤ M.F.b) {δK : ℝ} (hδK : δK ≤ 7 * M.L2) :
    (1 / (M.F.c : ℝ)) * (2 : ℝ) ^ ((1 - (1 - (1 + dExp) / 2) / 2) * M.L2) ≤ (2 : ℝ) ^ (-δK) := by
  have hm0 : (0 : ℝ) < M.F.m := M.m_pos
  have hm1 : (1 : ℝ) ≤ M.F.m := by exact_mod_cast (show 1 ≤ M.F.m by omega)
  have hN0 : (0 : ℝ) < M.N := by
    have : (0 : ℝ) < (M.F.m : ℝ) ^ 10 := by positivity
    have h' : ((M.F.m ^ 10 : ℕ) : ℝ) ≤ M.N := by exact_mod_cast hN
    push_cast at h'
    linarith
  have hc0 : (0 : ℝ) < M.F.c := by exact_mod_cast M.F.c_pos
  have hd1 := dExp_le_one
  have hd12 := half_le_dExp
  -- c ≥ m^8
  have hbN : (M.F.b : ℝ) * M.N = M.F.c := by
    unfold Flags.FlagSetup.b; field_simp
  have hN' : ((M.F.m : ℝ) ^ (10 : ℝ)) ≤ M.N := by
    have h := (show ((M.F.m ^ 10 : ℕ) : ℝ) ≤ M.N by exact_mod_cast hN)
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast at h
    exact h
  have hc8 : (M.F.m : ℝ) ^ (8 : ℝ) ≤ M.F.c := by
    have h1 : (M.F.m : ℝ) ^ (-(dExp + 1)) * (M.F.m : ℝ) ^ (10 : ℝ) ≤ M.F.b * M.N :=
      mul_le_mul hb hN' (by positivity) (M.b_pos.le)
    rw [← Real.rpow_add hm0, hbN] at h1
    refine le_trans ?_ h1
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  -- in base 2
  have hm2L : (M.F.m : ℝ) = (2 : ℝ) ^ M.L2 := by
    unfold TreeModel.L2; rw [Real.rpow_logb two_pos (by norm_num) hm0]
  have h1 : 1 / (M.F.c : ℝ) ≤ (2 : ℝ) ^ (-(8 * M.L2)) := by
    rw [div_le_iff₀ hc0]
    have : (2 : ℝ) ^ (-(8 * M.L2)) * (M.F.m : ℝ) ^ (8 : ℝ) = 1 := by
      rw [hm2L, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      ring_nf; exact Real.rpow_zero 2
    nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (-(8 * M.L2))]
  have hL0 := M.L2_nonneg
  have h2 : (2 : ℝ) ^ ((1 - (1 - (1 + dExp) / 2) / 2) * M.L2) ≤ (2 : ℝ) ^ M.L2 :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  calc (1 / (M.F.c : ℝ)) * (2 : ℝ) ^ ((1 - (1 - (1 + dExp) / 2) / 2) * M.L2)
      ≤ (2 : ℝ) ^ (-(8 * M.L2)) * (2 : ℝ) ^ M.L2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (-(7 * M.L2)) := by rw [← Real.rpow_add (by norm_num)]; ring_nf
    _ ≤ (2 : ℝ) ^ (-δK) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)


/-- The term `c n` against `t L₂` with `n ≤ C_s L₂/K`. -/
theorem lin_nL {c n Cs L2 K t : ℝ} (hc : 0 ≤ c) (hn : n ≤ Cs * (L2 / K)) (hK : 0 < K)
    (hL : 0 ≤ L2) (h : c * Cs ≤ t * K) : c * n ≤ t * L2 := by
  have h1 := mul_le_mul_of_nonneg_left hn hc
  have h3 := mul_le_mul_of_nonneg_right h (show 0 ≤ L2 / K by positivity)
  have e1 : c * (Cs * (L2 / K)) = c * Cs * (L2 / K) := by ring
  have e2 : t * K * (L2 / K) = t * L2 := by field_simp
  linarith

/-- The scales of the process are at least `δK 2^{-R}`. -/
theorem Dsc_ge {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (π : Proc N Φ C)
    {D0 : ℝ} (hδ : 0 < π.δK) (hD : D0 * 2 ^ π.nR ≤ π.δK) (l : ℕ) (g : Φ) : D0 ≤ π.Dsc l g := by
  show D0 ≤ Rectangles.Dh π.δK ((π.θ l (π.hist l g)).2.2 : ℕ)
  have hh := ((π.θ l (π.hist l g)).2.2).isLt
  unfold Rectangles.Dh
  rcases le_or_gt D0 0 with h0 | h0
  · exact h0.trans (by positivity)
  · rw [le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ ((π.θ l (π.hist l g)).2.2 : ℕ) ≤ 2 ^ π.nR :=
      pow_le_pow_right₀ (by norm_num) hh.le
    nlinarith

/-! ## The choice of the parameters -/

theorem half_nat_ge {K : ℕ} (hK : 2 ≤ K) : (K : ℝ) / 4 ≤ ((K / 2 : ℕ) : ℝ) := by
  have h : K ≤ 4 * (K / 2) := by omega
  have h' : (K : ℝ) ≤ 4 * ((K / 2 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

end Thm2_2
end Halving
