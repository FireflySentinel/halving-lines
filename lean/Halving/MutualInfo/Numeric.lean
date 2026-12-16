module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Field.GeomSum

/-!
# §6.3, Lemma 3.3: numerical lemmas

The scale distribution of §6.1, the origin-end density and the factor `1/ln 2` at the end of the
second flag, the estimates used when discarding horizontal positions and the lower bound for both
horizontal children (all in the proof of Proposition 6.2), and the final choice of `R` and `K` in
Lemma 3.3.

Notation: `a` stands for `δK`, so that `D_h = a·2^{-h}` (`h < R`).
-/

@[expose] public section

namespace Halving.MutualInfo

open Finset Real

/-- The scale `D_h = a · 2^{-h}` of §6.1, with `a = δK`. -/
noncomputable def Dsc (a : ℝ) (h : ℕ) : ℝ := a / 2 ^ h

/-- `Z = ∑_{h<R} 1 / D_h`. -/
noncomputable def Zsc (a : ℝ) (R : ℕ) : ℝ := ∑ h ∈ range R, 1 / Dsc a h

/-- `D̄ = R / Z`. -/
noncomputable def Dbar (a : ℝ) (R : ℕ) : ℝ := R / Zsc a R

/-- `Pr(D = D_h) = 1 / (Z D_h)`. -/
noncomputable def piSc (a : ℝ) (R : ℕ) (h : ℕ) : ℝ := 1 / (Zsc a R * Dsc a h)

theorem Dsc_pos {a : ℝ} (ha : 0 < a) (h : ℕ) : 0 < Dsc a h := by
  unfold Dsc
  positivity

theorem Zsc_eq {a : ℝ} (ha : 0 < a) (R : ℕ) : Zsc a R = (2 ^ R - 1) / a := by
  have h1 : ∀ h ∈ range R, 1 / Dsc a h = (1 / a) * 2 ^ h := by
    intro h _
    unfold Dsc
    field_simp
  unfold Zsc
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (2:ℝ) ≠ 1) R]
  field_simp
  norm_num

theorem Zsc_pos {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) : 0 < Zsc a R := by
  rw [Zsc_eq ha]
  have : (1:ℝ) < 2 ^ R := one_lt_pow₀ (by norm_num) hR.ne'
  exact div_pos (by linarith) ha

theorem sum_piSc {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) :
    ∑ h ∈ range R, piSc a R h = 1 := by
  have hZ := Zsc_pos ha hR
  have h1 : ∀ h ∈ range R, piSc a R h = (1 / Zsc a R) * (1 / Dsc a h) := by
    intro h _
    unfold piSc
    rw [one_div, one_div, one_div, mul_inv]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have : ∑ h ∈ range R, 1 / Dsc a h = Zsc a R := rfl
  rw [this]
  field_simp

/-- `E D = D̄`. -/
theorem mean_Dsc {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) :
    ∑ h ∈ range R, piSc a R h * Dsc a h = Dbar a R := by
  have hZ := Zsc_pos ha hR
  have h1 : ∀ h ∈ range R, piSc a R h * Dsc a h = 1 / Zsc a R := by
    intro h _
    have := (Dsc_pos ha h).ne'
    unfold piSc
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold Dbar
  ring

theorem Dbar_eq {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) :
    Dbar a R = R * a / (2 ^ R - 1) := by
  unfold Dbar
  rw [Zsc_eq ha]
  have : (1:ℝ) < 2 ^ R := one_lt_pow₀ (by norm_num) hR.ne'
  have h2 : (2:ℝ) ^ R - 1 ≠ 0 := (sub_pos.2 this).ne'
  field_simp

theorem Dbar_pos {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) : 0 < Dbar a R := by
  unfold Dbar
  exact div_pos (Nat.cast_pos.2 hR) (Zsc_pos ha hR)

/-- `D̄ ≤ δK`. -/
theorem Dbar_le {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) : Dbar a R ≤ a := by
  rw [Dbar_eq ha hR]
  have h0 : R + 1 ≤ 2 ^ R := Nat.lt_two_pow_self
  have h1 : ((R:ℝ) + 1) ≤ 2 ^ R := by exact_mod_cast h0
  have h2 : 0 < (2:ℝ) ^ R - 1 := by
    have : (1:ℝ) ≤ R := by exact_mod_cast hR
    linarith
  rw [div_le_iff₀ h2]
  have := mul_nonneg ha.le (by linarith : (0:ℝ) ≤ 2 ^ R - 1 - R)
  nlinarith

/-- `1 / (Z D̄) = 1 / R`. -/
theorem inv_Zsc_mul_Dbar {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) :
    1 / (Zsc a R * Dbar a R) = 1 / R := by
  have hZ := (Zsc_pos ha hR).ne'
  have hR' : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  unfold Dbar
  field_simp

/-- A weight `w_h ≤ C·D_h` has mean at most `C·D̄` under the scale distribution
(used for a bad event independent of `D`). -/
theorem mean_le_of_le_mul_Dsc {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) {C : ℝ}
    (w : ℕ → ℝ) (hw : ∀ h ∈ range R, w h ≤ C * Dsc a h) :
    ∑ h ∈ range R, piSc a R h * w h ≤ C * Dbar a R := by
  have hZ := Zsc_pos ha hR
  have hpi : ∀ h, 0 ≤ piSc a R h := fun h => by
    unfold piSc
    exact one_div_nonneg.2 (mul_nonneg hZ.le (Dsc_pos ha h).le)
  calc ∑ h ∈ range R, piSc a R h * w h ≤ ∑ h ∈ range R, piSc a R h * (C * Dsc a h) :=
        Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hw h hh) (hpi h)
    _ = ∑ h ∈ range R, C * (1 / Zsc a R) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        have := (Dsc_pos ha h).ne'
        have := hZ.ne'
        unfold piSc
        field_simp
    _ = C * Dbar a R := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        unfold Dbar
        ring

/-- Proposition 6.2: the origin-end density.  If the value `u` is counted at scale `D_h` only when
`u ≤ C·D_h`, its mean over the scale distribution is at most `2C / Z`. -/
theorem origin_density {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) {C u : ℝ} (hC : 0 < C)
    (hu : 0 ≤ u) (cnt : ℕ → Prop) [DecidablePred cnt]
    (hcnt : ∀ h, cnt h → u ≤ C * Dsc a h) :
    ∑ h ∈ range R, piSc a R h * (if cnt h then u else 0) ≤ 2 * C / Zsc a R := by
  have hZ := Zsc_pos ha hR
  have hpi : ∀ h, piSc a R h = 2 ^ h / (Zsc a R * a) := by
    intro h
    have := hZ.ne'
    have := ha.ne'
    unfold piSc Dsc
    field_simp
  have hsum : ∑ h ∈ range R, piSc a R h * (if cnt h then u else 0)
      = ∑ h ∈ (range R).filter cnt, piSc a R h * u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs <;> simp
  rw [hsum]
  rcases ((range R).filter cnt).eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.sum_empty]
    positivity
  · obtain ⟨x, hxS, hx⟩ := Finset.exists_max_image ((range R).filter cnt) id hne
    have hxcnt : cnt x := (Finset.mem_filter.1 hxS).2
    have hux : u * 2 ^ x ≤ C * a := by
      have h3 := hcnt x hxcnt
      unfold Dsc at h3
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h3
      exact h3
    have hgeo : ∑ h ∈ (range R).filter cnt, (2:ℝ) ^ h ≤ 2 * 2 ^ x := by
      calc ∑ h ∈ (range R).filter cnt, (2:ℝ) ^ h ≤ ∑ h ∈ range (x + 1), (2:ℝ) ^ h := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro h hh
              have := hx h hh
              simp only [id] at this
              simp only [Finset.mem_range]
              omega
            · intros
              positivity
        _ = 2 ^ (x + 1) - 1 := by
            rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
            norm_num
        _ ≤ 2 * 2 ^ x := by
            rw [pow_succ]
            linarith
    calc ∑ h ∈ (range R).filter cnt, piSc a R h * u
        = (u / (Zsc a R * a)) * ∑ h ∈ (range R).filter cnt, (2:ℝ) ^ h := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [hpi]
          ring
      _ ≤ (u / (Zsc a R * a)) * (2 * 2 ^ x) :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = 2 * (u * 2 ^ x) / (Zsc a R * a) := by ring
      _ ≤ 2 * (C * a) / (Zsc a R * a) := by gcongr
      _ = 2 * C / Zsc a R := by
          have := hZ.ne'
          have := ha.ne'
          field_simp

/-- `p log₂(1/p) ≤ (1 - p) / ln 2`. -/
theorem mul_logb_inv_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p * logb 2 (1 / p) ≤ (1 - p) / log 2 := by
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have h1 : log (1 / p) ≤ 1 / p - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : p * log (1 / p) ≤ 1 - p := by
    have h3 := mul_le_mul_of_nonneg_left h1 hp0.le
    have e : p * (1 / p - 1) = 1 - p := by
      have := hp0.ne'
      field_simp
    linarith
  unfold Real.logb
  rw [← mul_div_assoc]
  gcongr

/-- The factor at the end of the second flag: `p log₂(1/p) / (1 - p) ≤ 1 / ln 2`. -/
theorem secondFlag_factor {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * logb 2 (1 / p) / (1 - p) ≤ 1 / log 2 := by
  have h := mul_logb_inv_le hp0 hp1.le
  have h1 : 0 < 1 - p := by linarith
  rw [div_le_iff₀ h1]
  calc p * logb 2 (1 / p) ≤ (1 - p) / log 2 := h
    _ = 1 / log 2 * (1 - p) := by ring

/-- Proposition 6.2, second exclusion: a side with conditional probability `p > 1 - λ` contributes at most a
constant times the other side's truncated information, divided by `log₂(1/λ)`. -/
theorem heavy_side_le {lam p Ccut : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hp : 1 - lam < p)
    (hp1 : p < 1) (hcut : logb 2 (1 / lam) ≤ Ccut) :
    p * logb 2 (1 / p) ≤
      (1 / (log 2 * logb 2 (1 / lam))) * ((1 - p) * min (logb 2 (1 / (1 - p))) Ccut) := by
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hlam1 : 1 < 1 / lam := one_lt_one_div hl0 hl1
  have hL : 0 < logb 2 (1 / lam) := Real.logb_pos (by norm_num) hlam1
  have hle : logb 2 (1 / lam) ≤ logb 2 (1 / (1 - p)) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact one_div_le_one_div_of_le h1p (by linarith)
  have hmin : logb 2 (1 / lam) ≤ min (logb 2 (1 / (1 - p))) Ccut := le_min hle hcut
  have h2 := mul_logb_inv_le hp0 hp1.le
  calc p * logb 2 (1 / p) ≤ (1 - p) / log 2 := h2
    _ = (1 / (log 2 * logb 2 (1 / lam))) * ((1 - p) * logb 2 (1 / lam)) := by
        have := hL.ne'
        have := hlog2.ne'
        field_simp
    _ ≤ (1 / (log 2 * logb 2 (1 / lam))) * ((1 - p) * min (logb 2 (1 / (1 - p))) Ccut) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hmin h1p.le

/-- Proposition 6.2: both horizontal children have `σ`-probability at least `2^{-C₁₃ K}`. -/
theorem child_lower {K ca ε₁ C δ lamx D se c : ℝ} (hK : 1 ≤ K) (hca : 0 ≤ ca) (hε₁ : 0 ≤ ε₁)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hl0 : 0 < lamx) (hl1 : lamx ≤ 1) (hD0 : 0 ≤ D) (hD : D ≤ δ * K)
    (hse : (2:ℝ) ^ (-((ca + ε₁) * K)) ≤ se)
    (hc : (2:ℝ) ^ (-(C * D)) ≤ c ∨ lamx * (2:ℝ) ^ (-D) ≤ c) :
    (2:ℝ) ^ (-((ca + ε₁ + (C + 1) * δ + logb 2 (1 / lamx)) * K)) ≤ se * c := by
  have hK0 : 0 ≤ K := by linarith
  have hL1 : 0 ≤ logb 2 (1 / lamx) :=
    Real.logb_nonneg (by norm_num) ((one_le_one_div hl0 hl1))
  have hse0 : 0 ≤ se := le_trans (Real.rpow_nonneg (by norm_num) _) hse
  have h2 : (1:ℝ) ≤ 2 := by norm_num
  have hδK : 0 ≤ δ * K := by positivity
  rcases hc with hc | hc
  · calc (2:ℝ) ^ (-((ca + ε₁ + (C + 1) * δ + logb 2 (1 / lamx)) * K))
        ≤ (2:ℝ) ^ (-((ca + ε₁) * K)) * (2:ℝ) ^ (-(C * D)) := by
          rw [← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le h2
          nlinarith [mul_le_mul_of_nonneg_left hD hC, mul_nonneg hδ hK0, mul_nonneg hL1 hK0]
      _ ≤ se * c := mul_le_mul hse hc (Real.rpow_nonneg (by norm_num) _) hse0
  · have hlam : (2:ℝ) ^ (-logb 2 (1 / lamx)) = lamx := by
      have : logb 2 (1 / lamx) = -logb 2 lamx := by rw [one_div, Real.logb_inv]
      rw [this, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hl0]
    calc (2:ℝ) ^ (-((ca + ε₁ + (C + 1) * δ + logb 2 (1 / lamx)) * K))
        ≤ (2:ℝ) ^ (-((ca + ε₁) * K)) * ((2:ℝ) ^ (-logb 2 (1 / lamx)) * (2:ℝ) ^ (-D)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le h2
          nlinarith [hD, mul_le_mul_of_nonneg_left hK hL1, mul_nonneg (mul_nonneg hC hδ) hK0]
      _ ≤ se * c := by
          apply mul_le_mul hse _ (by positivity) hse0
          rw [hlam]
          exact hc

/-- Proposition 6.2, third exclusion (6.6): the discarded fraction of the horizontal weight. -/
theorem eq6_6_fraction {C C7 C11 δ ε₁ K N Db Ev b W : ℝ} (hC : 0 ≤ C) (hC7 : 0 ≤ C7)
    (hC11 : 0 ≤ C11) (hε₁ : 0 < ε₁) (hK : 0 < K) (hN : 0 ≤ N) (hDb : 0 < Db)
    (hDbK : Db ≤ δ * K) (hW : W = Db * N)
    (hEv : Ev ≤ C11 * C * W)
    (hb : b ≤ C7 * N * (3 * (2:ℝ) ^ (-(ε₁ * K / 3))) + 3 * Ev / (ε₁ * K)) :
    C * Db * b ≤ (3 * C * C7 * (2:ℝ) ^ (-(ε₁ * K / 3)) + 3 * C11 * C ^ 2 * δ / ε₁) * W := by
  subst hW
  set t : ℝ := (2:ℝ) ^ (-(ε₁ * K / 3)) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by norm_num) _
  have hW0 : 0 ≤ Db * N := by positivity
  have h1 : 0 ≤ C * Db := by positivity
  have h2 : 3 * Ev / (ε₁ * K) ≤ 3 * (C11 * C * (Db * N)) / (ε₁ * K) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have h3 : C * Db * b ≤ C * Db * (C7 * N * (3 * t) + 3 * (C11 * C * (Db * N)) / (ε₁ * K)) := by
    apply mul_le_mul_of_nonneg_left _ h1
    linarith
  have hk : 0 ≤ 3 * C11 * C ^ 2 * (Db * N) / (ε₁ * K) := by positivity
  have e1 : C * Db * (C7 * N * (3 * t) + 3 * (C11 * C * (Db * N)) / (ε₁ * K))
      = 3 * C * C7 * t * (Db * N) + (3 * C11 * C ^ 2 * (Db * N) / (ε₁ * K)) * Db := by
    have := hε₁.ne'
    have := hK.ne'
    field_simp
  have h4 : (3 * C11 * C ^ 2 * (Db * N) / (ε₁ * K)) * Db
      ≤ (3 * C11 * C ^ 2 * (Db * N) / (ε₁ * K)) * (δ * K) :=
    mul_le_mul_of_nonneg_left hDbK hk
  have e2 : (3 * C11 * C ^ 2 * (Db * N) / (ε₁ * K)) * (δ * K)
      = (3 * C11 * C ^ 2 * δ / ε₁) * (Db * N) := by
    have := hε₁.ne'
    have := hK.ne'
    field_simp
  calc C * Db * b ≤ _ := h3
    _ = _ := e1
    _ ≤ 3 * C * C7 * t * (Db * N) + (3 * C11 * C ^ 2 * (Db * N) / (ε₁ * K)) * (δ * K) := by linarith
    _ = _ := by rw [e2]; ring

/-- Lemma 3.3: collecting the constants of the per-segment bound into `C'(1 + 1/Z) K`. -/
theorem segment_const {C Z B r C13 K : ℝ} (hC : 0 ≤ C) (hZ : 0 < Z) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hC13 : 0 ≤ C13) (hK : 1 ≤ K) :
    (2 * C / Z + 1 / log 2) * ((B + r) * (r * (C13 * K + 2 ^ (r + 1) / log 2) + r * K)) ≤
      ((2 * C + 1 / log 2) * (B + r) * r * (C13 + 2 ^ (r + 1) / log 2 + 1)) * (1 + 1 / Z) * K := by
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < 1 / log 2 := by positivity
  have hP0 : 0 ≤ 2 ^ (r + 1) / log 2 := by positivity
  have hPK : 2 ^ (r + 1) / log 2 ≤ 2 ^ (r + 1) / log 2 * K := by nlinarith
  have hX : 2 * C / Z + 1 / log 2 ≤ (2 * C + 1 / log 2) * (1 + 1 / Z) := by
    have h1 : 0 ≤ 2 * C := by positivity
    have h2 : 0 ≤ (1 / log 2) / Z := by positivity
    have e : (2 * C + 1 / log 2) * (1 + 1 / Z)
        = 2 * C + 2 * C / Z + 1 / log 2 + (1 / log 2) / Z := by
      have := hZ.ne'
      field_simp
      ring
    linarith
  have hY : (B + r) * (r * (C13 * K + 2 ^ (r + 1) / log 2) + r * K)
      ≤ (B + r) * (r * (C13 + 2 ^ (r + 1) / log 2 + 1) * K) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hPK hr]
  calc (2 * C / Z + 1 / log 2) * ((B + r) * (r * (C13 * K + 2 ^ (r + 1) / log 2) + r * K))
      ≤ ((2 * C + 1 / log 2) * (1 + 1 / Z)) * ((B + r) * (r * (C13 + 2 ^ (r + 1) / log 2 + 1) * K)) :=
        mul_le_mul hX hY (by positivity) (by positivity)
    _ = _ := by ring

/-- Lemma 3.3: the per-segment bound times the number of segments, relative to `W_* K`. -/
theorem total_rel {C7 Cs χ Z Db R N K : ℝ} (hχ : 0 < χ) (hZ : 0 < Z) (hDb : 0 < Db)
    (hR : 0 < R) (hZDb : 1 / (Z * Db) = 1 / R) :
    C7 * N * (Cs * (1 + 1 / Z) * K) / χ = (C7 * Cs / χ) * (1 / Db + 1 / R) * (Db * N * K) := by
  have hR' : (1:ℝ) / R = 1 / (Z * Db) := hZDb.symm
  rw [hR']
  have := hχ.ne'
  have := hZ.ne'
  have := hDb.ne'
  field_simp

/-- Lemma 3.3: first `R` large, then `K` large. -/
theorem choose_R_K {δ M χ ε₂ : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hχ : 0 < χ) (hε₂ : 0 < ε₂) :
    ∃ R₀ : ℕ, 0 < R₀ ∧ ∀ R : ℕ, R₀ ≤ R → ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      M * (1 / Dbar (δ * K) R + 1 / R) ≤ ε₂ * χ := by
  have hε0 : 0 < ε₂ * χ := mul_pos hε₂ hχ
  refine ⟨⌈2 * M / (ε₂ * χ)⌉₊ + 1, Nat.succ_pos _, fun R hR => ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le (Nat.succ_pos _) hR
  have hRr : (0:ℝ) < R := by exact_mod_cast hRpos
  have hRge : 2 * M / (ε₂ * χ) ≤ R := by
    have h1 : 2 * M / (ε₂ * χ) ≤ ⌈2 * M / (ε₂ * χ)⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 * M / (ε₂ * χ)⌉₊ + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hR
    push_cast at h2
    linarith
  have hMR : M / R ≤ ε₂ * χ / 2 := by
    rw [div_le_iff₀ hRr]
    rw [div_le_iff₀ hε0] at hRge
    nlinarith
  refine ⟨2 * M * 2 ^ R / (R * δ * (ε₂ * χ)) + 1, by positivity, fun K hK => ?_⟩
  have hK0 : 0 < K := by
    have : 0 ≤ 2 * M * 2 ^ R / (R * δ * (ε₂ * χ)) := by positivity
    linarith
  have ha : 0 < δ * K := mul_pos hδ hK0
  have hKK : 2 * M * 2 ^ R ≤ (K - 1) * (R * δ * (ε₂ * χ)) :=
    (div_le_iff₀ (by positivity)).1 (by linarith)
  have hpos : 0 < R * (δ * K) := by positivity
  have hmain : M * (2 ^ R - 1) / (R * (δ * K)) ≤ ε₂ * χ / 2 := by
    rw [div_le_iff₀ hpos]
    have h2R : (0:ℝ) < 2 ^ R := by positivity
    have h3 : 0 ≤ R * δ * (ε₂ * χ) := by positivity
    nlinarith [mul_nonneg hM h2R.le, mul_nonneg hM zero_le_one]
  rw [Dbar_eq ha hRpos, one_div_div, mul_add, ← mul_div_assoc]
  linarith [hmain, hMR, mul_div_assoc M 1 (R:ℝ), mul_one_div M (R:ℝ)]

end Halving.MutualInfo
