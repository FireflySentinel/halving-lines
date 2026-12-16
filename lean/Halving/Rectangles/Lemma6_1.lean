module

public import Halving.Rectangles.PathInfo

/-!
# §6.2: the bound for `z` in the proof of Lemma 6.1, the path end and (6.2)

* `lemma6_1_z_tail`, `lemma6_1_z_expect`: comparing the extra records of each segment with the uniform
  distribution on its categories, `z ≤ ∑_l log₂ #categories_l + s` outside probability `2^{-s}`.
* `path_end_min`: from (5.2) and (6.4), `β min(v, L - t - z) ≤ (d - d_q) t + d z + errors`.
* `path_end_ptw`: if moreover `t + z ≤ (1 - 3Δ/4) L` and the right side is at most `βΔL/4`, then
  `v ≤ ΔL/4` and `ℓ ≤ (1 - Δ/2) L`.
* `am_eq_of_atom`: (5.2) applies to the complete path, because the path atom is
  `{S ∈ I_f} ∩ {P ∈ U_f}`.
* `path_end`: all of §6.2 on one finite path model: the exceptional probability is at most
  `4·2^{-s} + ε₁₇/x`, off it `ℓ ≤ a₂ L`, and (6.2) holds with the error
  `E₁₁ + β ℓ_max ℙ(exception)`.
* `cond_point_mass_le`, `point_mass_bound`, `rpow_neg_lt_two_rpow`: off the exceptions every
  point has conditional mass at most `2^{a₂L}/(bN) ≤ m^{a₂+e-10} < 2^{-D}`, so there is no
  indivisible heavy atom there.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Halving
namespace Rectangles

open Finset

namespace Filt

variable {Ω : Type*} [Fintype Ω] {K : Type*} [DecidableEq K] (F : Filt Ω K)

/-- If, inside the node of `ω` at step `k`, the next history is determined by a record `rec` with
values in a finite set `RS`, every family of distinct children has at most `|RS|` members.
With the record sets of §6.1 (`categories_le`) this gives the hypothesis of the bound for `z` in the proof of
Lemma 6.1. -/
theorem card_children_le_of_record {Rc : Type*} [DecidableEq Rc] (k : ℕ) (ω : Ω) (rec : Ω → Rc)
    (RS : Finset Rc)
    (hrec : ∀ ω₁ ω₂, F.obs k ω₁ = F.obs k ω → F.obs k ω₂ = F.obs k ω → rec ω₁ = rec ω₂ →
      F.obs (k + 1) ω₁ = F.obs (k + 1) ω₂)
    (hRS : ∀ ω', F.obs k ω' = F.obs k ω → rec ω' ∈ RS)
    (T : Finset Ω) (hT : ∀ ω' ∈ T, F.obs k ω' = F.obs k ω) (hinj : Set.InjOn (F.obs (k + 1)) T) :
    T.card ≤ RS.card := by
  apply card_le_card_of_injOn rec (fun ω' hω' => hRS ω' (hT ω' hω'))
  intro ω₁ h₁ ω₂ h₂ heq
  exact hinj h₁ h₂ (hrec ω₁ ω₂ (hT ω₁ h₁) (hT ω₂ h₂) heq)

end Filt

/-- With `cz_l = C D_l + 2(b₀+1)` and `D_l ≤ δK` on at most `n` segments:
`∑_l cz_l ≤ n (C δK + 2(b₀+1))`, which is `C₉ C δ L + O_A(𝒩)` in the bound for `z` (proof of Lemma 6.1) when `n ≤ C₇ L / K`. -/
theorem sum_cz_le (n : ℕ) (C δK b0 : ℝ) (hC : 0 ≤ C) (Dl : ℕ → ℝ) (hD : ∀ l, Dl l ≤ δK) :
    ∑ l ∈ range n, (C * Dl l + 2 * (b0 + 1)) ≤ n * (C * δK + 2 * (b0 + 1)) := by
  calc _ ≤ ∑ l ∈ range n, (C * δK + 2 * (b0 + 1)) :=
        sum_le_sum fun l _ => by nlinarith [hD l]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

namespace SegModel

variable {Ω : Type*} [Fintype Ω] {K A : Type*} [DecidableEq K] [DecidableEq A]
variable (M : SegModel Ω K A)

/-! ### The bound for `z` in the proof of Lemma 6.1 -/

/-- **The bound for `z` (proof of Lemma 6.1), tail form.**  If every family of distinct children of the extra step of segment `l`
has at most `2^{cz_l}` members, then `ℙ{z > ∑_l cz_l + s} ≤ 2^{-s}`. -/
theorem lemma6_1_z_tail (cz : ℕ → Ω → ℝ)
    (hczm : ∀ l ω ω', M.obs (3 * l + 2) ω = M.obs (3 * l + 2) ω' → cz l ω = cz l ω')
    (hcat : ∀ l ω (R : Finset Ω), (∀ ω' ∈ R, M.obs (3 * l + 2) ω' = M.obs (3 * l + 2) ω) →
      Set.InjOn (M.obs (3 * l + 2 + 1)) R → (R.card : ℝ) ≤ (2 : ℝ) ^ cz l ω)
    (n : ℕ) (s : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => ∑ l ∈ range n, cz l ω + s < M.z n ω), M.μ ω
      ≤ (2 : ℝ) ^ (-s) := by
  set wZ : ℕ → Ω → ℝ := fun l ω => (2 : ℝ) ^ (-cz l ω) with hwZ
  have hpos : ∀ l ω, 0 < wZ l ω := fun l ω => Real.rpow_pos_of_pos (by norm_num) _
  have hwm : ∀ l ω ω', M.obs (3 * l + 2 + 1) ω = M.obs (3 * l + 2 + 1) ω' → wZ l ω = wZ l ω' := by
    intro l ω ω' h
    simp only [hwZ]
    rw [hczm l ω ω' (M.obs_succ _ ω ω' h)]
  have hwn : ∀ l ω, M.toFilt.nodeSum (3 * l + 2) (wZ l) ω ≤ 1 := by
    intro l ω
    apply M.toFilt.nodeSum_le_of_children (3 * l + 2) (wZ l) (fun ω => (hpos l ω).le)
      (hwm l) ω 1
    intro R hR hinj
    calc ∑ ω' ∈ R, wZ l ω' = ∑ ω' ∈ R, (2 : ℝ) ^ (-cz l ω) := by
          apply sum_congr rfl; intro ω' hω'
          simp only [hwZ]; rw [hczm l ω' ω (hR ω' hω')]
      _ = (R.card : ℝ) * (2 : ℝ) ^ (-cz l ω) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ cz l ω * (2 : ℝ) ^ (-cz l ω) :=
          mul_le_mul_of_nonneg_right (hcat l ω R hR hinj) (hpos l ω).le
      _ = 1 := by rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  refine le_trans (sum_filter_le_of_imp M.nonneg _ _ ?_)
    (M.seg_tail 2 (by norm_num) wZ (fun l ω => (hpos l ω).le) hwm hwn
      (fun l ω _ => hpos l ω) n s)
  intro ω hω h
  have : ∑ l ∈ range n, Real.logb 2 (wZ l ω / M.toFilt.cond (3 * l + 2) ω)
      = M.z n ω - ∑ l ∈ range n, cz l ω := by
    rw [z, ← sum_sub_distrib]
    apply sum_congr rfl; intro l _
    rw [Real.logb_div (hpos l ω).ne' (M.toFilt.cond_pos _ hω).ne', hwZ, Real.logb_rpow
      (by norm_num) (by norm_num), zl, Filt.info]
    ring
  rw [this]; linarith

/-- **The bound for `z` (proof of Lemma 6.1), expectation form:** `E z ≤ E ∑_l cz_l`. -/
theorem lemma6_1_z_expect (hμ : ∀ ω, 0 < M.μ ω) (cz : ℕ → Ω → ℝ)
    (hczm : ∀ l ω ω', M.obs (3 * l + 2) ω = M.obs (3 * l + 2) ω' → cz l ω = cz l ω')
    (hcat : ∀ l ω (R : Finset Ω), (∀ ω' ∈ R, M.obs (3 * l + 2) ω' = M.obs (3 * l + 2) ω) →
      Set.InjOn (M.obs (3 * l + 2 + 1)) R → (R.card : ℝ) ≤ (2 : ℝ) ^ cz l ω)
    (n : ℕ) :
    ∑ ω, M.μ ω * M.z n ω ≤ ∑ ω, M.μ ω * ∑ l ∈ range n, cz l ω := by
  set wZ : ℕ → Ω → ℝ := fun l ω => (2 : ℝ) ^ (-cz l ω) with hwZ
  have hpos : ∀ l ω, 0 < wZ l ω := fun l ω => Real.rpow_pos_of_pos (by norm_num) _
  have hwm : ∀ l ω ω', M.obs (3 * l + 2 + 1) ω = M.obs (3 * l + 2 + 1) ω' → wZ l ω = wZ l ω' := by
    intro l ω ω' h
    simp only [hwZ]
    rw [hczm l ω ω' (M.obs_succ _ ω ω' h)]
  have hwn : ∀ l ω, M.toFilt.nodeSum (3 * l + 2) (wZ l) ω ≤ 1 := by
    intro l ω
    apply M.toFilt.nodeSum_le_of_children (3 * l + 2) (wZ l) (fun ω => (hpos l ω).le)
      (hwm l) ω 1
    intro R hR hinj
    calc ∑ ω' ∈ R, wZ l ω' = ∑ ω' ∈ R, (2 : ℝ) ^ (-cz l ω) := by
          apply sum_congr rfl; intro ω' hω'
          simp only [hwZ]; rw [hczm l ω' ω (hR ω' hω')]
      _ = (R.card : ℝ) * (2 : ℝ) ^ (-cz l ω) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ cz l ω * (2 : ℝ) ^ (-cz l ω) :=
          mul_le_mul_of_nonneg_right (hcat l ω R hR hinj) (hpos l ω).le
      _ = 1 := by rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have h := M.seg_expect 2 (by norm_num) wZ (fun l ω => (hpos l ω).le) hwm hwn hμ hpos n
  have : ∀ ω, ∑ l ∈ range n, Real.logb 2 (wZ l ω / M.toFilt.cond (3 * l + 2) ω)
      = M.z n ω - ∑ l ∈ range n, cz l ω := by
    intro ω
    rw [z, ← sum_sub_distrib]
    apply sum_congr rfl; intro l _
    rw [Real.logb_div (hpos l ω).ne' (M.toFilt.cond_pos _ (hμ ω)).ne', hwZ, Real.logb_rpow
      (by norm_num) (by norm_num), zl, Filt.info]
    ring
  simp only [this, mul_sub, sum_sub_distrib] at h
  linarith

theorem z_nonneg (n : ℕ) {ω : Ω} (hω : 0 < M.μ ω) : 0 ≤ M.z n ω :=
  sum_nonneg fun _ _ => M.toFilt.info_nonneg _ hω

theorem t_nonneg (n : ℕ) {ω : Ω} (hω : 0 < M.μ ω) : 0 ≤ M.t n ω :=
  sum_nonneg fun _ _ => M.toFilt.info_nonneg _ hω

theorem v_nonneg (n : ℕ) {ω : Ω} (hω : 0 < M.μ ω) : 0 ≤ M.v n ω :=
  sum_nonneg fun _ _ => M.toFilt.info_nonneg _ hω

end SegModel

/-! ### The algebra of §6.2 -/

/-- From (5.2) and (6.4): `β min(v, L - t - z) ≤ (d - d_q) t + d z + E₁ + E₂`, `β = 1 - d`. -/
theorem path_end_min {d dq t v z L rfI E1 E2 : ℝ} (hd : d ≤ 1)
    (h11 : rfI ≤ d * (t + v + z) + (1 - d) * max (t + v + z - L) 0 + E1)
    (h22 : dq * t + v ≤ rfI + E2) :
    (1 - d) * min v (L - t - z) ≤ (d - dq) * t + d * z + E1 + E2 := by
  have hβ : 0 ≤ 1 - d := by linarith
  rcases le_total (t + v + z - L) 0 with h | h
  · rw [max_eq_right h] at h11
    calc (1 - d) * min v (L - t - z) ≤ (1 - d) * v :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hβ
      _ ≤ _ := by linear_combination h11 + h22
  · rw [max_eq_left h] at h11
    calc (1 - d) * min v (L - t - z) ≤ (1 - d) * (L - t - z) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hβ
      _ ≤ _ := by linear_combination h11 + h22

theorem v_le_of_min {β v w c : ℝ} (hβ : 0 < β) (hmin : β * min v w ≤ β * c) (hw : c < w) :
    v ≤ c := by
  have h := le_of_mul_le_mul_left hmin hβ
  rcases min_le_iff.1 h with h1 | h1
  · exact h1
  · exact absurd h1 (not_le.2 hw)

/-- **§6.2, the path end, pathwise.**  With `Δ = 1 - a₀ > 0`: if `t + z ≤ (1 - 3Δ/4) L` and
`(d - d_q) t + d z + E₁ + E₂ ≤ βΔL/4`, then `v ≤ ΔL/4` and `ℓ = t + v + z ≤ (1 - Δ/2) L`. -/
theorem path_end_ptw {d dq t v z L rfI E1 E2 Δ : ℝ} (hd : d < 1) (hL : 0 < L) (hΔ : 0 < Δ)
    (h11 : rfI ≤ d * (t + v + z) + (1 - d) * max (t + v + z - L) 0 + E1)
    (h22 : dq * t + v ≤ rfI + E2)
    (htz : t + z ≤ (1 - 3 * Δ / 4) * L)
    (hrhs : (d - dq) * t + d * z + E1 + E2 ≤ (1 - d) * (Δ * L / 4)) :
    v ≤ Δ * L / 4 ∧ t + v + z ≤ (1 - Δ / 2) * L := by
  have hmin := path_end_min hd.le h11 h22
  have hv : v ≤ Δ * L / 4 :=
    v_le_of_min (by linarith : (0 : ℝ) < 1 - d) (le_trans hmin hrhs)
      (by nlinarith : Δ * L / 4 < L - t - z)
  exact ⟨hv, by nlinarith⟩

namespace SegModel

variable {Ω : Type*} [Fintype Ω] {K A : Type*} [DecidableEq K] [DecidableEq A]
variable {M : SegModel Ω K A}

open Classical in
/-- Probability of the event `{S ∈ I, P ∈ U}`. -/
noncomputable def probSU {X Y : Type*} (μ : Ω → ℝ) (P : Ω → X) (S : Ω → Y) (I : Set Y)
    (U : Set X) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => S ω ∈ I ∧ P ω ∈ U), μ ω

open Classical in
/-- **(5.2) applies to complete paths.**  If the path atom after `n` segments is
`{S ∈ I_f} ∩ {P ∈ U_f}` (§6.1), its probability is that of this event. -/
theorem am_eq_of_atom {X Y : Type*} (P : Ω → X) (S : Ω → Y) (k : ℕ) (cellF : Ω → Set Y)
    (labF : Ω → Set X)
    (hatom : ∀ ω ω', M.obs k ω' = M.obs k ω ↔ (S ω' ∈ cellF ω ∧ P ω' ∈ labF ω)) (ω : Ω) :
    M.toFilt.am k ω = probSU M.μ P S (cellF ω) (labF ω) := by
  unfold Filt.am atomMass massOf probSU
  apply sum_congr _ (fun _ _ => rfl)
  ext ω'
  simp only [mem_filter, mem_univ, true_and]
  exact hatom ω ω'

variable {q Cq Cv C8 : ℝ}

open Classical in
/-- **§6.2: the path end and (6.2).**

Inputs: the path model `M` with flags of positive probability; local masses `R` satisfying (5.1),
(5.4), (5.3) along the path; the final atom `{S ∈ I_f, P ∈ U_f}` with `r_f = r(I_f, U_f)`; (5.2) for
every event `{S ∈ I, P ∈ U}` with error `E₁₁`; the stopping information `∑ a_l ≥ a₀ L` with
`E ∑ a_l ≤ a₀ L + ε₁₇` (from Corollary 4.3); category counts `2^{cz_l}` with `∑_l cz_l ≤ Z_c` (for the bound for `z`);
`ℓ ≤ ℓ_max`.  Under the numerical conditions `hc1`, `hc2` (the choices of §6.2: `δ` small,
`d - d_q` small, `K` large), the exceptional event `{ℓ > (1 - Δ/2) L}` has probability at most
`4·2^{-s} + ε₁₇/x`, and `E[-log r_f] ≤ d E ℓ + E₁₁ + β ℓ_max ℙ(exception)`, which is (6.2). -/
theorem path_end (hμ : ∀ ω, 0 < M.μ ω) (R : M.RData q Cq Cv C8)
    (hCq : 0 < Cq) (hCv : 0 < Cv) (hC8 : 0 < C8) (hq : 0 < q)
    {X Y : Type*} (P : Ω → X) (S : Ω → Y) (r : Set Y → Set X → ℝ) (n : ℕ)
    (cellF : Ω → Set Y) (labF : Ω → Set X)
    (hatom : ∀ ω ω', M.obs (3 * n) ω' = M.obs (3 * n) ω ↔ (S ω' ∈ cellF ω ∧ P ω' ∈ labF ω))
    (hrf : ∀ ω, R.rr (3 * n) ω = r (cellF ω) (labF ω))
    (d L E11 : ℝ)
    (h11 : ∀ (I : Set Y) (U : Set X), 0 < probSU M.μ P S I U →
      -Real.logb 2 (r I U) ≤ d * (-Real.logb 2 (probSU M.μ P S I U))
        + (1 - d) * max (-Real.logb 2 (probSU M.μ P S I U) - L) 0 + E11)
    (a0 eps17 : ℝ) (h17a : ∀ ω, a0 * L ≤ M.aSum n ω)
    (h17b : ∑ ω, M.μ ω * M.aSum n ω ≤ a0 * L + eps17)
    (cz : ℕ → Ω → ℝ)
    (hczm : ∀ l ω ω', M.obs (3 * l + 2) ω = M.obs (3 * l + 2) ω' → cz l ω = cz l ω')
    (hcat : ∀ l ω (T : Finset Ω), (∀ ω' ∈ T, M.obs (3 * l + 2) ω' = M.obs (3 * l + 2) ω) →
      Set.InjOn (M.obs (3 * l + 2 + 1)) T → (T.card : ℝ) ≤ (2 : ℝ) ^ cz l ω)
    (Zc : ℝ) (hZc : ∀ ω, ∑ l ∈ range n, cz l ω ≤ Zc)
    (ellMax : ℝ) (hellMax : ∀ ω, M.ell n ω ≤ ellMax) (hellMax0 : 0 ≤ ellMax)
    (s x : ℝ) (hx : 0 < x)
    (hd0 : 0 ≤ d) (hd1 : d < 1) (hdq : 1 / q ≤ d) (hL : 0 < L) (ha0 : a0 < 1)
    (hc1 : x + 2 * s + Zc ≤ (1 - a0) * L / 4)
    (hc2 : (d - 1 / q) * L + d * (Zc + s) + E11
        + (n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8) + (1 + 1 / q) * s)
        ≤ (1 - d) * ((1 - a0) * L / 4)) :
    (∑ ω ∈ univ.filter (fun ω => (1 - (1 - a0) / 2) * L < M.ell n ω), M.μ ω
        ≤ 4 * (2 : ℝ) ^ (-s) + eps17 / x) ∧
    (∑ ω, M.μ ω * (-Real.logb 2 (R.rr (3 * n) ω))
        ≤ d * ∑ ω, M.μ ω * M.ell n ω + E11
          + (1 - d) * ellMax * ∑ ω ∈ univ.filter (fun ω => (1 - (1 - a0) / 2) * L < M.ell n ω),
              M.μ ω) := by
  set Δ := 1 - a0 with hΔdef
  have hΔ : 0 < Δ := by linarith
  set E22 := n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8) + (1 + 1 / q) * s
  -- (5.2) along the path
  have h11p : ∀ ω, -Real.logb 2 (R.rr (3 * n) ω)
      ≤ d * M.ell n ω + (1 - d) * max (M.ell n ω - L) 0 + E11 := by
    intro ω
    have hpr := am_eq_of_atom P S (3 * n) cellF labF hatom ω
    have hpos : 0 < probSU M.μ P S (cellF ω) (labF ω) := hpr ▸ M.toFilt.am_pos _ (hμ ω)
    have := h11 (cellF ω) (labF ω) hpos
    rw [← hpr, ← hrf ω] at this
    exact this
  -- the four bad events
  set B1 : Ω → Prop := fun ω => M.aSum n ω + s < M.t n ω
  set B2 : Ω → Prop := fun ω => x ≤ M.aSum n ω - a0 * L
  set B3 : Ω → Prop := fun ω => ∑ l ∈ range n, cz l ω + s < M.z n ω
  set B4 : Ω → Prop := fun ω => -Real.logb 2 (R.rr (3 * n) ω) + E22 < (1 / q) * M.t n ω + M.v n ω
  have hB1 : ∑ ω ∈ univ.filter B1, M.μ ω ≤ (2 : ℝ) ^ (-s) := M.lemma6_1_t_tail n s
  have hB2 : ∑ ω ∈ univ.filter B2, M.μ ω ≤ eps17 / x := by
    have hm := markov M.nonneg (fun ω => M.aSum n ω - a0 * L)
      (fun ω => by have := h17a ω; linarith) x hx B2 (fun ω _ h => h)
    refine le_trans hm (div_le_div_of_nonneg_right ?_ hx.le)
    calc ∑ ω, M.μ ω * (M.aSum n ω - a0 * L)
        = ∑ ω, M.μ ω * M.aSum n ω - (∑ ω, M.μ ω) * (a0 * L) := by
          rw [sum_mul, ← sum_sub_distrib]; apply sum_congr rfl; intro ω _; ring
      _ ≤ eps17 := by rw [M.total]; linarith
  have hB3 : ∑ ω ∈ univ.filter B3, M.μ ω ≤ (2 : ℝ) ^ (-s) := M.lemma6_1_z_tail cz hczm hcat n s
  have hB4 : ∑ ω ∈ univ.filter B4, M.μ ω ≤ 2 * (2 : ℝ) ^ (-s) := by
    have h := R.eq6_4_tail hCq hCv hq hC8 n s
    refine le_trans (le_of_eq ?_) h
    apply sum_congr _ (fun _ _ => rfl)
    ext ω; simp only [mem_filter, mem_univ, true_and, B4, E22]
    constructor <;> intro h <;> linarith
  -- off the bad events, ℓ ≤ (1 - Δ/2) L
  have hgood : ∀ ω, ¬ B1 ω → ¬ B2 ω → ¬ B3 ω → ¬ B4 ω → M.ell n ω ≤ (1 - Δ / 2) * L := by
    intro ω h1 h2 h3 h4
    simp only [B1, B2, B3, B4, not_lt, not_le] at h1 h2 h3 h4
    have hz0 := M.z_nonneg n (hμ ω)
    have hZ := hZc ω
    have htz : M.t n ω + M.z n ω ≤ (1 - 3 * Δ / 4) * L := by
      simp only [hΔdef]; nlinarith
    have ht : M.t n ω ≤ L := by nlinarith
    have hrhs : (d - 1 / q) * M.t n ω + d * M.z n ω + E11 + E22 ≤ (1 - d) * (Δ * L / 4) := by
      have e1 : (d - 1 / q) * M.t n ω ≤ (d - 1 / q) * L :=
        mul_le_mul_of_nonneg_left ht (by linarith)
      have e2 : d * M.z n ω ≤ d * (Zc + s) := mul_le_mul_of_nonneg_left (by linarith) hd0
      have : (1 - d) * (Δ * L / 4) = (1 - d) * ((1 - a0) * L / 4) := by rw [hΔdef]
      linarith
    have h22 : (1 / q) * M.t n ω + M.v n ω ≤ -Real.logb 2 (R.rr (3 * n) ω) + E22 := h4
    have h11' := h11p ω
    rw [M.ell_eq n (hμ ω)] at h11' ⊢
    exact (path_end_ptw hd1 hL hΔ h11' h22 htz hrhs).2
  -- exceptional probability
  have hEx : ∀ ω, (1 - (1 - a0) / 2) * L < M.ell n ω → B1 ω ∨ (B2 ω ∨ (B3 ω ∨ B4 ω)) := by
    intro ω hω
    by_contra hcon
    simp only [not_or] at hcon
    have := hgood ω hcon.1 hcon.2.1 hcon.2.2.1 hcon.2.2.2
    rw [hΔdef] at this
    linarith
  have hprob : ∑ ω ∈ univ.filter (fun ω => (1 - (1 - a0) / 2) * L < M.ell n ω), M.μ ω
      ≤ 4 * (2 : ℝ) ^ (-s) + eps17 / x := by
    have s1 := sum_filter_le_add M.nonneg (fun ω => (1 - (1 - a0) / 2) * L < M.ell n ω) B1
      (fun ω => B2 ω ∨ (B3 ω ∨ B4 ω)) hEx
    have s2 := sum_filter_le_add M.nonneg (fun ω => B2 ω ∨ (B3 ω ∨ B4 ω)) B2
      (fun ω => B3 ω ∨ B4 ω) (fun ω h => h)
    have s3 := sum_filter_le_add M.nonneg (fun ω => B3 ω ∨ B4 ω) B3 B4 (fun ω h => h)
    linarith
  refine ⟨hprob, ?_⟩
  -- (6.2)
  have hpos_part : ∀ ω, M.μ ω * max (M.ell n ω - L) 0
      ≤ M.μ ω * (if (1 - (1 - a0) / 2) * L < M.ell n ω then ellMax else 0) := by
    intro ω
    apply mul_le_mul_of_nonneg_left _ (M.nonneg ω)
    split_ifs with h
    · exact max_le (by linarith [hellMax ω]) hellMax0
    · rw [not_lt] at h
      exact le_of_eq (max_eq_right (by nlinarith))
  have hsum_pos : ∑ ω, M.μ ω * max (M.ell n ω - L) 0
      ≤ ellMax * ∑ ω ∈ univ.filter (fun ω => (1 - (1 - a0) / 2) * L < M.ell n ω), M.μ ω := by
    calc _ ≤ ∑ ω, M.μ ω * (if (1 - (1 - a0) / 2) * L < M.ell n ω then ellMax else 0) :=
          sum_le_sum fun ω _ => hpos_part ω
      _ = _ := by
          rw [sum_filter, mul_sum]
          apply sum_congr rfl; intro ω _
          split_ifs <;> ring
  have hβ : 0 ≤ 1 - d := by linarith
  have hsplit : ∑ ω, M.μ ω * (d * M.ell n ω + (1 - d) * max (M.ell n ω - L) 0 + E11)
      = d * ∑ ω, M.μ ω * M.ell n ω + E11 + (1 - d) * ∑ ω, M.μ ω * max (M.ell n ω - L) 0 := by
    have hE : ∑ ω, M.μ ω * E11 = E11 := by rw [← sum_mul, M.total, one_mul]
    have h1 : ∀ ω, M.μ ω * (d * M.ell n ω + (1 - d) * max (M.ell n ω - L) 0 + E11)
        = d * (M.μ ω * M.ell n ω) + (1 - d) * (M.μ ω * max (M.ell n ω - L) 0)
          + M.μ ω * E11 := fun ω => by ring
    rw [sum_congr rfl (fun ω _ => h1 ω), sum_add_distrib, sum_add_distrib, ← mul_sum,
      ← mul_sum, hE]
    ring
  have hmain : ∑ ω, M.μ ω * (-Real.logb 2 (R.rr (3 * n) ω))
      ≤ ∑ ω, M.μ ω * (d * M.ell n ω + (1 - d) * max (M.ell n ω - L) 0 + E11) :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h11p ω) (M.nonneg ω)
  rw [hsplit] at hmain
  have := mul_le_mul_of_nonneg_left hsum_pos hβ
  nlinarith

/-! ### No indivisible heavy atom off the exceptions -/

/-- Every history before the extra subdivision has probability at least that of the complete
path, `2^{-ℓ}`; so the conditional mass of any point given it is at most its original mass times
`2^{ℓ}`. -/
theorem cond_point_mass_le {X : Type*} [DecidableEq X] (P : Ω → X) (n k : ℕ) (hk : k ≤ 3 * n)
    {ω : Ω} (hω : 0 < M.μ ω) (a2L : ℝ) (hell : M.ell n ω ≤ a2L) (p : X) :
    (∑ ω' ∈ univ.filter (fun ω' => M.obs k ω' = M.obs k ω ∧ P ω' = p), M.μ ω') / M.toFilt.am k ω
      ≤ (∑ ω' ∈ univ.filter (fun ω' => P ω' = p), M.μ ω') * (2 : ℝ) ^ a2L := by
  have hk0 := M.toFilt.am_pos k hω
  have hn0 := M.toFilt.am_pos (3 * n) hω
  have hnum : ∑ ω' ∈ univ.filter (fun ω' => M.obs k ω' = M.obs k ω ∧ P ω' = p), M.μ ω'
      ≤ ∑ ω' ∈ univ.filter (fun ω' => P ω' = p), M.μ ω' := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro ω' h; simp only [mem_filter, mem_univ, true_and] at h ⊢; exact h.2
    · intro ω' _ _; exact M.nonneg ω'
  have hinv : 1 / M.toFilt.am k ω ≤ (2 : ℝ) ^ a2L := by
    have h1 : 1 / M.toFilt.am k ω ≤ 1 / M.toFilt.am (3 * n) ω :=
      one_div_le_one_div_of_le hn0 (M.toFilt.am_anti hk ω)
    have h2 : 1 / M.toFilt.am (3 * n) ω = (2 : ℝ) ^ M.ell n ω := by
      rw [ell, Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn0,
        one_div]
    rw [h2] at h1
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hell)
  calc _ = (∑ ω' ∈ univ.filter (fun ω' => M.obs k ω' = M.obs k ω ∧ P ω' = p), M.μ ω')
        * (1 / M.toFilt.am k ω) := by ring
    _ ≤ (∑ ω' ∈ univ.filter (fun ω' => P ω' = p), M.μ ω') * (2 : ℝ) ^ a2L :=
        mul_le_mul hnum hinv (by positivity)
          (sum_nonneg fun ω' _ => M.nonneg ω')

end SegModel

/-- `2^{a log₂ m} = m^a`. -/
theorem two_rpow_mul_logb (a m : ℝ) (hm : 0 < m) : (2 : ℝ) ^ (a * Real.logb 2 m) = m ^ a := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hm]

/-- With `b ≥ m^{-e}` (from Lemma 2.4) and `N ≥ m^{10}`: `m^{a₂} / (bN) ≤ m^{a₂ + e - 10}`. -/
theorem point_mass_bound (m b N a2 e : ℝ) (hm : 0 < m) (hb : m ^ (-e) ≤ b)
    (hN : m ^ (10 : ℝ) ≤ N) : m ^ a2 / (b * N) ≤ m ^ (a2 + e - 10) := by
  have h1 : 0 < m ^ (-e) := Real.rpow_pos_of_pos hm _
  have h2 : 0 < m ^ (10 : ℝ) := Real.rpow_pos_of_pos hm _
  have hbN : m ^ (-e) * m ^ (10 : ℝ) ≤ b * N :=
    mul_le_mul hb hN h2.le (le_trans h1.le hb)
  have hprod : m ^ (-e) * m ^ (10 : ℝ) = m ^ (10 - e) := by
    rw [← Real.rpow_add hm]; ring_nf
  rw [hprod] at hbN
  have h3 : 0 < m ^ (10 - e) := Real.rpow_pos_of_pos hm _
  calc m ^ a2 / (b * N) ≤ m ^ a2 / m ^ (10 - e) :=
        div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hm _).le h3 hbN
    _ = m ^ (a2 + e - 10) := by rw [← Real.rpow_sub hm]; ring_nf

/-- `m^{-c} < 2^{-D}` once `m > 2^{D/c}`. -/
theorem rpow_neg_lt_two_rpow (D c m : ℝ) (hc : 0 < c) (hm : (2 : ℝ) ^ (D / c) < m) :
    m ^ (-c) < (2 : ℝ) ^ (-D) := by
  have h0 : 0 < (2 : ℝ) ^ (D / c) := Real.rpow_pos_of_pos (by norm_num) _
  have hm0 : 0 < m := lt_trans h0 hm
  have h1 : ((2 : ℝ) ^ (D / c)) ^ c < m ^ c := Real.rpow_lt_rpow h0.le hm hc
  rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ D hc.ne'] at h1
  rw [Real.rpow_neg hm0.le, Real.rpow_neg (by norm_num)]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num) _) h1

/-- **No heavy atom off the exceptions (§6.2).**  If `ℓ ≤ a₂ L` with `L = log₂ m`, every point has
original mass at most `1/(bN)`, `b ≥ m^{-e}`, `N ≥ m^{10}` and `a₂ + e < 10`, then for
`m > 2^{D/(10 - a₂ - e)}` the conditional mass of every point given any history before the extra
subdivision is below `2^{-D}`, so no indivisible heavy atom occurs. -/
theorem no_heavy_atom {Ω : Type*} [Fintype Ω] {K A : Type*} [DecidableEq K] [DecidableEq A]
    (M : SegModel Ω K A) {X : Type*} [DecidableEq X] (P : Ω → X) (n k : ℕ) (hk : k ≤ 3 * n)
    {ω : Ω} (hω : 0 < M.μ ω) (m b N a2 e D : ℝ) (hm1 : 0 < m)
    (hell : M.ell n ω ≤ a2 * Real.logb 2 m)
    (hpt : ∀ p, ∑ ω' ∈ univ.filter (fun ω' => P ω' = p), M.μ ω' ≤ 1 / (b * N))
    (hb : m ^ (-e) ≤ b) (hN : m ^ (10 : ℝ) ≤ N) (hexp : a2 + e < 10)
    (hm : (2 : ℝ) ^ (D / (10 - a2 - e)) < m) (p : X) :
    (∑ ω' ∈ univ.filter (fun ω' => M.obs k ω' = M.obs k ω ∧ P ω' = p), M.μ ω') / M.toFilt.am k ω
      < (2 : ℝ) ^ (-D) := by
  have h1 := M.cond_point_mass_le P n k hk hω _ hell p
  rw [two_rpow_mul_logb a2 m hm1] at h1
  have hbpos : 0 < b := lt_of_lt_of_le (Real.rpow_pos_of_pos hm1 _) hb
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hm1 _) hN
  have h2 : (∑ ω' ∈ univ.filter (fun ω' => P ω' = p), M.μ ω') * m ^ a2 ≤ m ^ a2 / (b * N) := by
    rw [div_eq_mul_one_div, mul_comm (m ^ a2)]
    exact mul_le_mul_of_nonneg_right (hpt p) (Real.rpow_pos_of_pos hm1 _).le
  have h3 := point_mass_bound m b N a2 e hm1 hb hN
  have h4 := rpow_neg_lt_two_rpow D (10 - a2 - e) m (by linarith) hm
  have : a2 + e - 10 = -(10 - a2 - e) := by ring
  rw [this] at h3
  linarith

end Rectangles
end Halving
