module

public import Halving.KSetsGeom
public import Halving.Fekete
public import Halving.Core

/-!
# `k`-sets and `k`-edges

For every `ε > 0` there is a constant `C` such that every set of `n` points in the plane with no
three collinear has at most `C n^{1+ε}` `k`-sets for every `1 ≤ k < n`, and at most `C n^{1+ε}`
`k`-edges for every `k` (`kSets_kEdges_upper`).

The proof: after a generic shear, a `k`-edge is a swap of the sweep at rank `k + 1` or
`n - 1 - k`, and a `k`-set is a marked set at rank `k` or the complement of one at rank `n - k`
(`KSets.kEdges_card_le`, `KSets.kSets_card_le`).  One small window around each swap slope gives
`1 / n ≤ A X` for `X` swaps at one rank (`KSets.inv_mem_AValues`), and `A m ≤ C m^{-(1-ε)}`
bounds `X`.

`kSets_kEdges_of_A` assumes the bound on `A` (the conclusion of `A_bound_of_core`),
`kSets_kEdges_of_core` the statement of `core`, `kSets_kEdges_of_dExp_eq_one` the equation
`dExp = 1`; `kSets_kEdges_upper` uses `core`.
-/

@[expose] public section

namespace Halving

open Finset

namespace KSets

/-- Under `A m ≤ C₀ m^{-ρ}`, a sweep of `N` points has at most `(C₀ N)^γ` tie slopes of swap
pairs with a given number of points above, where `ρ γ = 1`. -/
theorem swapSlopes_card_le {C₀ ρ γ : ℝ} (hC₀ : 0 < C₀) (hγ : 0 < γ) (hργ : ρ * γ = 1)
    (hA : ∀ m : ℕ, 1 ≤ m → A m ≤ C₀ * (m : ℝ) ^ (-ρ)) {N : ℕ} (hN : 0 < N)
    (C : Sweep (Fin N)) (a : ℕ) :
    ((swapSlopes C a).card : ℝ) ≤ (C₀ * N) ^ γ := by
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases hX : (swapSlopes C a).card = 0
  · rw [hX, Nat.cast_zero]
    exact Real.rpow_nonneg (by positivity) _
  have hX1 : 1 ≤ (swapSlopes C a).card := Nat.one_le_iff_ne_zero.2 hX
  have hle : (1 : ℝ) / N ≤ A (swapSlopes C a).card :=
    le_csSup (AValues_bddAbove hX1) (inv_mem_AValues hN C a)
  have hb := hA _ hX1
  have hX0 : (0 : ℝ) < ((swapSlopes C a).card : ℝ) := by exact_mod_cast hX1
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((swapSlopes C a).card : ℝ) ^ ρ := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; exact Real.rpow_pos_of_pos hX0 _
  have hneg : ((swapSlopes C a).card : ℝ) ^ (-ρ) = P⁻¹ := by
    rw [hP, Real.rpow_neg hX0.le]
  rw [hneg] at hb
  have h1 : (1 : ℝ) / N ≤ C₀ * P⁻¹ := hle.trans hb
  have h2 : P ≤ C₀ * N := by
    have h3 : P * (1 / (N : ℝ)) ≤ P * (C₀ * P⁻¹) := mul_le_mul_of_nonneg_left h1 hP0.le
    have h4 : P * (C₀ * P⁻¹) = C₀ := by field_simp
    rw [h4] at h3
    have h5 : P / (N : ℝ) ≤ C₀ := by simpa [div_eq_mul_inv] using h3
    rw [div_le_iff₀ hn0] at h5
    linarith
  calc ((swapSlopes C a).card : ℝ) = P ^ γ := by
        rw [hP, ← Real.rpow_mul hX0.le, hργ, Real.rpow_one]
    _ ≤ (C₀ * N) ^ γ := Real.rpow_le_rpow hP0.le h2 hγ.le

end KSets

open KSets in
/-- `k`-sets and `k`-edges from the bound on `A`: for every `ε > 0` there is `C` such that every
set `S` with no three collinear has at most `C |S|^{1+ε}` `k`-sets for every `1 ≤ k < |S|` and at
most `C |S|^{1+ε}` `k`-edges for every `k`. -/
theorem kSets_kEdges_of_A
    (hA : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → A m ≤ C * (m : ℝ) ^ (-(1 - ε)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S →
      (∀ k : ℕ, 1 ≤ k → k < S.card → ((kSets S k).card : ℝ) ≤ C * (S.card : ℝ) ^ (1 + ε)) ∧
      ∀ k : ℕ, ((kEdges S k).card : ℝ) ≤ C * (S.card : ℝ) ^ (1 + ε) := by
  have h1ε : (1 : ℝ) + ε ≠ 0 := by positivity
  obtain ⟨C₀, hC₀, hb⟩ := hA (ε / (1 + ε)) (by positivity)
  have hργ : (1 - ε / (1 + ε)) * (1 + ε) = 1 := by
    rw [one_sub_div h1ε, div_mul_cancel₀ _ h1ε]; ring
  have hkey : ∀ {N : ℕ}, 0 < N → ∀ (C : Sweep (Fin N)) (a : ℕ),
      ((swapSlopes C a).card : ℝ) ≤ C₀ ^ (1 + ε) * (N : ℝ) ^ (1 + ε) := by
    intro N hN C a
    have := swapSlopes_card_le hC₀ (by positivity) hργ hb hN C a
    rwa [Real.mul_rpow hC₀.le (Nat.cast_nonneg _)] at this
  have hC₀γ : 0 ≤ C₀ ^ (1 + ε) := Real.rpow_nonneg hC₀.le _
  refine ⟨2 * C₀ ^ (1 + ε) + 2, by positivity, fun S hS => ⟨fun k hk1 hkn => ?_, fun k => ?_⟩⟩
  · -- `k`-sets
    have hn : 0 < S.card := by omega
    obtain ⟨P, hPinj, t, C, hSP, htB, hx, hy⟩ := exists_shear S ((kSets S k).image (sepSlope S k))
    have ht : ∀ T ∈ kSets S k, t ≠ sepSlope S k T := by
      intro T hT e
      apply htB
      rw [e]
      exact mem_image_of_mem _ hT
    have hle := kSets_card_le hS hPinj hSP hx hy ht
    have h1 := hkey hn C (k - 1)
    have h2 := hkey hn C (S.card - k - 1)
    have hnγ : (1 : ℝ) ≤ (S.card : ℝ) ^ (1 + ε) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
    have hle' : ((kSets S k).card : ℝ) ≤
        (swapSlopes C (k - 1)).card + 1 + ((swapSlopes C (S.card - k - 1)).card + 1) := by
      exact_mod_cast hle
    nlinarith
  · -- `k`-edges
    by_cases hn : S.card = 0
    · have h0 : (kEdges S k).card = 0 := by
        classical
        unfold kEdges
        apply Nat.eq_zero_of_le_zero
        calc _ ≤ (S.powersetCard 2).card := card_le_card (filter_subset _ _)
          _ = 0 := by rw [card_powersetCard, hn]; rfl
      rw [h0, Nat.cast_zero]
      positivity
    · have hn' : 0 < S.card := Nat.pos_of_ne_zero hn
      obtain ⟨P, hPinj, t, C, hSP, -, hx, hy⟩ := exists_shear S ∅
      have hle := kEdges_card_le hS k hPinj hSP hx hy
      have h1 := hkey hn' C k
      have h2 := hkey hn' C (S.card - 2 - k)
      have hnγ : (1 : ℝ) ≤ (S.card : ℝ) ^ (1 + ε) :=
        Real.one_le_rpow (by exact_mod_cast hn') (by linarith)
      have hle' : ((kEdges S k).card : ℝ) ≤
          (swapSlopes C k).card + (swapSlopes C (S.card - 2 - k)).card := by
        exact_mod_cast hle
      nlinarith

/-- `k`-sets and `k`-edges from the statement of `core`. -/
theorem kSets_kEdges_of_core
    (hcore : ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, 2 ≤ l ∧ A l ≤ (l : ℝ) ^ (-(1 - ε))) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S →
      (∀ k : ℕ, 1 ≤ k → k < S.card → ((kSets S k).card : ℝ) ≤ C * (S.card : ℝ) ^ (1 + ε)) ∧
      ∀ k : ℕ, ((kEdges S k).card : ℝ) ≤ C * (S.card : ℝ) ^ (1 + ε) :=
  kSets_kEdges_of_A (A_bound_of_core hcore) ε hε

/-- `k`-sets and `k`-edges from `dExp = 1`. -/
theorem kSets_kEdges_of_dExp_eq_one (hd : dExp = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S →
      (∀ k : ℕ, 1 ≤ k → k < S.card → ((kSets S k).card : ℝ) ≤ C * (S.card : ℝ) ^ (1 + ε)) ∧
      ∀ k : ℕ, ((kEdges S k).card : ℝ) ≤ C * (S.card : ℝ) ^ (1 + ε) :=
  kSets_kEdges_of_core (core_of_dExp_eq_one hd) ε hε

/-- For every `ε > 0` there is a constant `C` such that every set of `n` points in the plane with
no three collinear has at most `C n^{1+ε}` `k`-sets for every `1 ≤ k < n`, and at most
`C n^{1+ε}` `k`-edges for every `k`. -/
theorem kSets_kEdges_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S →
      (∀ k : ℕ, 1 ≤ k → k < S.card → ((kSets S k).card : ℝ) ≤ C * (S.card : ℝ) ^ (1 + ε)) ∧
      ∀ k : ℕ, ((kEdges S k).card : ℝ) ≤ C * (S.card : ℝ) ^ (1 + ε) :=
  kSets_kEdges_of_core core ε hε

end Halving
