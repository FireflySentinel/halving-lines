module

public import Halving.Covariance.Comparisons

/-!
# §3 of the paper, Lemma 3.2

**Lemma 3.2.**  On a probability space take 0 ≤ a, b' ≤ 1 and w = z - a b'.  H is a
w-window and T a z-window; the sample f has w(f), z(f) at distance at least ε₀ 2^B from their
boundaries.  ρ₀ is the law of (a, w) given H, τ the law of a given T, and τ has mass at least
ω > 0 on each of two sets at distance at least γ.  Refine a, b', w, z to cells of width at most
2^{-r} (labels ah, bh, wh, zh); two fine b'-cells B₁, B₂ at distance at least κ₀ each meet H
with positive probability, and (3.7) holds with χ.  Then for every c, if B is large,
for suitable r and χ > 0,

    ρ₀{|w - w(f)| ≤ 2^c} ≤ C_loc 2^{-B}                                       (3.8)

with C_loc depending only on c, ε₀, γ, κ₀.

Formalization.  The probability space is a finite type Ω with weights μ ≥ 0 (conditional
laws are formed with mass and avg, the relative entropy is kl, in bits).  H and T are events;
the hypothesis "at distance at least ε₀ 2^B from the boundary" is used in the form: every ω
with |w ω - w f| ≤ ε₀ 2^B lies in H, and every ω with |z ω - z f| ≤ ε₀ 2^B lies in T.
B_ν is the event {bh = β_ν}.  The second line of (3.7) reads
𝔼[1_T · D_KL(𝓛(â | T, b̂', ẑ) ‖ 𝓛(â | T)) | H, B_ν] ≤ χ, written with
T.indicator and the event T ∩ {bh = bh ω ∧ zh = zh ω}.  The two separated sets for τ are
arbitrary sets J₁, J₂ of reals.  The conclusion is stated without division:
μ(H ∩ {|w - w f| ≤ 2^c}) ≤ C₁₂ 2^{-B} μ(H), with C₁₂ = 8 (2^c + 3)/ε₀ + 1.

Proof (as in the paper).  Put w₀ = w(f), R = ε₀ 2^B/4, h = 2^c + 3, κ = h/(R - h) and let
φ be the test function phi κ R (t on [-h, h], linear to 0 at ±R).  Choose b_ν on B_ν, ordered
so that Δ = b₁ - b₂ ≥ κ₀.  For ν = 1, 2 the expectation 𝔼_ρ₀[(a - ā) φ(w - w₀ + a b₁)] is
within 4R√χ + (2R + 5)2^{-r} of 𝔼[C_ν(z - w₀) | H, B_ν], where C_ν(t) = 𝔼_τ[(a - ā) φ(t + a(b₁ - b_ν))]
(step_all).  C₁ = 0, while C₂ = Δ V on |t| ≤ h - 1 and C₂ ≥ -κ Δ V everywhere, V the variance
of τ, which is at least ω γ²/4.  This bounds σ₂{|z - w₀| ≤ h - 1} (lemma3_2_core), and the
first line of (3.7) carries the bound to ρ₀{|w - w₀| ≤ 2^c} (lemma3_2_final).
-/

@[expose] public section

namespace Halving.Covariance

open Finset

universe u v₁ v₂ v₃ v₄

/-- The choice of constants at the end of Lemma 3.2. -/
theorem lemma3_2_arith {h R ε₀ P κ s ρ u : ℝ} (hε₀ : 0 < ε₀) (hP : 0 < P)
    (hR : R = ε₀ * P / 4) (hRh : 2 * h < R) (hh : 0 ≤ h) (hκ : κ = h / (R - h)) (hu : 0 < u)
    (hs1 : s ≤ 1 / (4 * P)) (hs2 : s ≤ u / (32 * R * P)) (hρ : ρ ≤ u / (8 * (2 * R + 5) * P)) :
    κ + 2 * (4 * R * s + (2 * R + 5) * ρ) / u + 2 * s ≤ (8 * h / ε₀ + 1) / P := by
  have hRpos : 0 < R := by linarith
  have hRh' : 0 < R - h := by linarith
  have hκle : κ ≤ 2 * h / R := by
    rw [hκ, div_le_div_iff₀ hRh' hRpos]
    nlinarith [mul_nonneg hh (by linarith : 0 ≤ R - 2 * h)]
  have hκle' : 2 * h / R = 8 * h / ε₀ / P := by
    rw [hR]
    field_simp
    ring
  have e1 : 4 * R * s ≤ u / (8 * P) := by
    calc 4 * R * s ≤ 4 * R * (u / (32 * R * P)) :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = u / (8 * P) := by field_simp; ring
  have e2 : (2 * R + 5) * ρ ≤ u / (8 * P) := by
    calc (2 * R + 5) * ρ ≤ (2 * R + 5) * (u / (8 * (2 * R + 5) * P)) :=
          mul_le_mul_of_nonneg_left hρ (by positivity)
      _ = u / (8 * P) := by field_simp
  have e3 : 2 * (4 * R * s + (2 * R + 5) * ρ) / u ≤ 1 / (2 * P) := by
    have h1 : 2 * (4 * R * s + (2 * R + 5) * ρ) / u ≤ 2 * (u / (8 * P) + u / (8 * P)) / u :=
      div_le_div_of_nonneg_right (by linarith) hu.le
    have h2 : 2 * (u / (8 * P) + u / (8 * P)) / u = 1 / (2 * P) := by
      field_simp
      ring
    linarith
  have e4 : 2 * s ≤ 1 / (2 * P) := by
    calc 2 * s ≤ 2 * (1 / (4 * P)) := by linarith
      _ = 1 / (2 * P) := by field_simp; ring
  have e5 : (8 * h / ε₀ + 1) / P = 8 * h / ε₀ / P + 1 / (2 * P) + 1 / (2 * P) := by
    field_simp
    ring
  linarith

/-- **Lemma 3.2** of the paper, (3.7), (3.8). -/
theorem lemma3_2 (c : ℕ) (ε₀ γ κ₀ : ℝ) (hε₀ : 0 < ε₀) (hγ : 0 < γ) (hκ₀ : 0 < κ₀) :
    ∃ C₁₂ : ℝ, 0 < C₁₂ ∧ ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ∀ ω₀ : ℝ, 0 < ω₀ →
    ∃ r : ℕ, ∃ χ : ℝ, 0 < χ ∧
    ∀ {Ω : Type u} [Fintype Ω] (μ : Ω → ℝ) (a b w z : Ω → ℝ)
      {α : Type v₁} {β : Type v₂} {γ' : Type v₃} {δ : Type v₄}
      (ah : Ω → α) (bh : Ω → β) (wh : Ω → γ') (zh : Ω → δ)
      (H T : Set Ω) (f : Ω) (β₁ β₂ : β) (J₁ J₂ : Set ℝ),
      (∀ ω, 0 ≤ μ ω) →
      (∀ ω, 0 ≤ a ω ∧ a ω ≤ 1) → (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) → (∀ ω, w ω = z ω - a ω * b ω) →
      (∀ ω ω', ah ω = ah ω' → |a ω - a ω'| ≤ 1 / 2 ^ r) →
      (∀ ω ω', bh ω = bh ω' → |b ω - b ω'| ≤ 1 / 2 ^ r) →
      (∀ ω ω', wh ω = wh ω' → |w ω - w ω'| ≤ 1 / 2 ^ r) →
      (∀ ω ω', zh ω = zh ω' → |z ω - z ω'| ≤ 1 / 2 ^ r) →
      (∀ ω, |w ω - w f| ≤ ε₀ * 2 ^ B → ω ∈ H) →
      (∀ ω, |z ω - z f| ≤ ε₀ * 2 ^ B → ω ∈ T) →
      0 < mass μ T →
      (∀ x ∈ J₁, ∀ y ∈ J₂, γ ≤ |x - y|) →
      ω₀ * mass μ T ≤ mass μ (T ∩ {ω | a ω ∈ J₁}) →
      ω₀ * mass μ T ≤ mass μ (T ∩ {ω | a ω ∈ J₂}) →
      (∀ ω ω', bh ω = β₁ → bh ω' = β₂ → κ₀ ≤ |b ω - b ω'|) →
      0 < mass μ (H ∩ {ω | bh ω = β₁}) → 0 < mass μ (H ∩ {ω | bh ω = β₂}) →
      kl μ (fun ω => (ah ω, wh ω)) (H ∩ {ω | bh ω = β₁}) H ≤ χ →
      kl μ (fun ω => (ah ω, wh ω)) (H ∩ {ω | bh ω = β₂}) H ≤ χ →
      avg μ (H ∩ {ω | bh ω = β₁})
        (T.indicator fun ω => kl μ ah (T ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}) T) ≤ χ →
      avg μ (H ∩ {ω | bh ω = β₂})
        (T.indicator fun ω => kl μ ah (T ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}) T) ≤ χ →
      mass μ (H ∩ {ω | |w ω - w f| ≤ 2 ^ c}) ≤ C₁₂ / 2 ^ B * mass μ H := by
  obtain ⟨h, hhdef⟩ : ∃ x : ℝ, x = 2 ^ c + 3 := ⟨_, rfl⟩
  have hh0 : 0 ≤ h := by rw [hhdef]; positivity
  refine ⟨8 * h / ε₀ + 1, by positivity, ?_⟩
  obtain ⟨B₀, hB₀⟩ := pow_unbounded_of_one_lt (8 * h / ε₀) (by norm_num : (1 : ℝ) < 2)
  refine ⟨B₀, fun B hB ω₀ hω₀ => ?_⟩
  have h2B : (0 : ℝ) < 2 ^ B := by positivity
  obtain ⟨R, hRdef⟩ : ∃ x : ℝ, x = ε₀ * 2 ^ B / 4 := ⟨_, rfl⟩
  have hRh : 2 * h < R := by
    have h1 : (2 : ℝ) ^ B₀ ≤ 2 ^ B := pow_le_pow_right₀ (by norm_num) hB
    have h2 : 8 * h / ε₀ < 2 ^ B := lt_of_lt_of_le hB₀ h1
    rw [div_lt_iff₀ hε₀] at h2
    rw [hRdef]
    linarith
  have hh3 : 3 ≤ h := by
    rw [hhdef]
    have : (0 : ℝ) ≤ 2 ^ c := by positivity
    linarith
  have hR : 0 < R := by linarith
  obtain ⟨v₀, hv₀def⟩ : ∃ x : ℝ, x = ω₀ * γ ^ 2 / 4 := ⟨_, rfl⟩
  have hv₀ : 0 < v₀ := by rw [hv₀def]; positivity
  obtain ⟨s, hsdef⟩ : ∃ x : ℝ, x = min (1 / (4 * 2 ^ B)) (κ₀ * v₀ / (32 * R * 2 ^ B)) :=
    ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; apply lt_min <;> positivity
  have hs1 : s ≤ 1 / (4 * 2 ^ B) := by rw [hsdef]; exact min_le_left _ _
  have hs2 : s ≤ κ₀ * v₀ / (32 * R * 2 ^ B) := by rw [hsdef]; exact min_le_right _ _
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one
    (show 0 < κ₀ * v₀ / (8 * (2 * R + 5) * 2 ^ B) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨r, s ^ 2, by positivity, ?_⟩
  intro Ω _ μ a b w z α β γ' δ ah bh wh zh H T f β₁ β₂ J₁ J₂ hμ ha hb hwz hah hbh hwh hzh hH hT
    hTpos hJ hJ₁ hJ₂ hsep hpos₁ hpos₂ hkl₁ hkl₂ hkl₁' hkl₂'
  obtain ⟨ρ, hρdef⟩ : ∃ x : ℝ, x = 1 / 2 ^ r := ⟨_, rfl⟩
  rw [← hρdef] at hah hbh hwh hzh
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hρr : ρ < κ₀ * v₀ / (8 * (2 * R + 5) * 2 ^ B) := by
    rw [hρdef, ← one_div_pow]
    exact hr
  have hsq : √(s ^ 2) = s := Real.sqrt_sq hs.le
  -- the slope bound κ = h/(R - h) of the test function
  obtain ⟨κ, hκdef⟩ : ∃ x : ℝ, x = h / (R - h) := ⟨_, rfl⟩
  have hRh' : 0 < R - h := by linarith
  have hκR : κ * (R - h) = h := by rw [hκdef]; exact div_mul_cancel₀ _ hRh'.ne'
  have hκ0 : 0 ≤ κ := by rw [hκdef]; exact div_nonneg hh0 hRh'.le
  have hκ1 : κ ≤ 1 := by rw [hκdef, div_le_one hRh']; linarith
  -- the mean and the variance of τ
  obtain ⟨ā, hādef⟩ : ∃ x : ℝ, x = avg μ T a := ⟨_, rfl⟩
  have hcent : avg μ T (fun ω => a ω - ā) = 0 := by
    rw [avg_sub, avg_const hTpos.ne', hādef, sub_self]
  have hā : 0 ≤ ā ∧ ā ≤ 1 := by
    rw [hādef]
    exact ⟨avg_nonneg hμ fun ω _ _ => (ha ω).1, avg_le_of_le hμ zero_le_one fun ω _ _ => (ha ω).2⟩
  have hV : v₀ ≤ avg μ T (fun ω => (a ω - ā) * a ω) := by
    rw [hv₀def]
    exact var_lower hμ hTpos hcent hγ hJ hJ₁ hJ₂
  -- the window where H and T both hold
  have h4R : ε₀ * 2 ^ B = 4 * R := by rw [hRdef]; ring
  have hzone : ∀ ω, |z ω - w f| ≤ R + 3 → ω ∈ H ∧ ω ∈ T := by
    intro ω hω
    have hzw := abs_z_sub_w_le ha hb hwz
    constructor
    · apply hH
      have h1 := abs_sub_le (w ω) (z ω) (w f)
      have h2 := hzw ω
      rw [abs_sub_comm] at h2
      linarith
    · apply hT
      have h1 := abs_sub_le (z ω) (w f) (z f)
      have h2 := hzw f
      rw [abs_sub_comm] at h2
      linarith
  -- representatives b_ν of the two verticals
  obtain ⟨ω₁, hω₁, -⟩ := exists_of_mass_ne_zero hpos₁.ne'
  obtain ⟨ω₂, hω₂, -⟩ := exists_of_mass_ne_zero hpos₂.ne'
  have hb₁ : ∀ ω, bh ω = β₁ → |b ω - b ω₁| ≤ ρ := fun ω h' => hbh ω ω₁ (h'.trans hω₁.2.symm)
  have hb₂ : ∀ ω, bh ω = β₂ → |b ω - b ω₂| ≤ ρ := fun ω h' => hbh ω ω₂ (h'.trans hω₂.2.symm)
  have hsep' := hsep ω₁ ω₂ hω₁.2 hω₂.2
  have hkey : mass μ (H ∩ {ω | |w ω - w f| ≤ 2 ^ c}) ≤
      (κ + 2 * (4 * R * √(s ^ 2) + (2 * R + 5) * ρ) / (κ₀ * v₀) + 2 * √(s ^ 2)) *
        mass μ H := by
    rcases le_total (b ω₂) (b ω₁) with hle | hle
    · rw [abs_of_nonneg (by linarith)] at hsep'
      exact lemma3_2_core hμ ha hb hwz hρ0 hρ1 hah hwh hzh hzone hcent hā hR hκ0 hκ1 hκR hv₀
        hV hb₁ hb₂ (hb ω₁) hκ₀ hsep' (by linarith [(hb ω₁).2, (hb ω₂).1]) hpos₁ hpos₂ hkl₁ hkl₂
        hkl₁' hkl₂' c hhdef
    · rw [abs_of_nonpos (by linarith), neg_sub] at hsep'
      exact lemma3_2_core hμ ha hb hwz hρ0 hρ1 hah hwh hzh hzone hcent hā hR hκ0 hκ1 hκR hv₀
        hV hb₂ hb₁ (hb ω₂) hκ₀ hsep' (by linarith [(hb ω₂).2, (hb ω₁).1]) hpos₂ hpos₁ hkl₂ hkl₁
        hkl₂' hkl₁' c hhdef
  rw [hsq] at hkey
  refine hkey.trans (mul_le_mul_of_nonneg_right ?_ (mass_nonneg hμ H))
  exact lemma3_2_arith hε₀ h2B hRdef hRh hh0 hκdef (mul_pos hκ₀ hv₀) hs1 hs2 hρr.le

end Halving.Covariance
