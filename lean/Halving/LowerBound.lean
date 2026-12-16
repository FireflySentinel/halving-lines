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

/-! ### (6.1): the information z of the recorded labels -/

lemma logb_natCast_nonneg (n : ℕ) : 0 ≤ logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact logb_nonneg (by norm_num) (by exact_mod_cast h)

lemma sum_ite_card_le_one {Lb : Type*} [DecidableEq Lb] (U S : Finset Lb) :
    ∑ b ∈ U, (if b ∈ S then 1 / (S.card : ℝ) else 0) ≤ 1 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc : (U.filter (· ∈ S)).card ≤ S.card := card_le_card fun b hb => (mem_filter.1 hb).2
  rcases Nat.eq_zero_or_pos S.card with h | h
  · simp [h]
  · rw [mul_one_div, div_le_one (by exact_mod_cast h)]
    exact_mod_cast hc

lemma sum_ite_fib_le {Ω Lb : Type*} [Fintype Ω] [DecidableEq Lb] (σ : Ω → ℝ)
    (hσ : ∀ ω, 0 ≤ σ ω) (lab : Ω → Lb) (U S : Finset Lb) :
    ∑ b ∈ U, (if b ∈ S then fibMass σ lab b else 0) ≤ ∑ ω, σ ω := by
  have hfib0 : ∀ b, 0 ≤ fibMass σ lab b := fun b => sum_nonneg fun ω _ => hσ ω
  rw [← sum_filter]
  calc ∑ b ∈ U with b ∈ S, fibMass σ lab b ≤ ∑ b ∈ S, fibMass σ lab b :=
        sum_le_sum_of_subset_of_nonneg (fun b hb => (mem_filter.1 hb).2) (fun b _ _ => hfib0 b)
    _ = ∑ ω with lab ω ∈ S, σ ω := by
        rw [← sum_fiberwise_of_maps_to (s := univ.filter fun ω => lab ω ∈ S) (t := S) (g := lab)
          (fun ω hω => (mem_filter.1 hω).2)]
        refine sum_congr rfl fun b hb => ?_
        unfold fibMass
        rw [filter_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext ω; simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h; exact ⟨h ▸ hb, h⟩
        · intro h; exact h.2
    _ ≤ ∑ ω, σ ω := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun ω _ _ => hσ ω)

/-- (6.1) for one selected segment, the end condition fixed.  The recorded label is lab ω
(the ordinary leaf, the class of an O-leaf, or one of the remaining labels such as the
indivisible heavy atom), together with ext ω (the b₀ extra layers, |E| = 4^{b₀}).  Then the
expected information of the record is at most E[1_ord M] + P(O) log₂ #classes plus
log₂ #rest + log₂ |E| + log₂ 3 + 2. -/
theorem eq6_1_local {Ω Lb E : Type*} [Fintype Ω] [DecidableEq Lb] [Fintype E] [DecidableEq E]
    (σ : Ω → ℝ) (hσ : ∀ ω, 0 ≤ σ ω) (hσ1 : ∑ ω, σ ω ≤ 1)
    (lab : Ω → Lb) (ext : Ω → E) (Ord Ocl Rest : Finset Lb)
    (hcover : ∀ ω, lab ω ∈ Ord ∨ lab ω ∈ Ocl ∨ lab ω ∈ Rest) :
    ∑ ω, σ ω * (-logb 2 (fibMass σ (fun ω => (lab ω, ext ω)) (lab ω, ext ω)))
      ≤ ∑ ω with lab ω ∈ Ord, σ ω * (-logb 2 (fibMass σ lab (lab ω)))
        + (∑ ω with lab ω ∈ Ocl, σ ω) * logb 2 Ocl.card
        + logb 2 Rest.card + logb 2 (Fintype.card E) + logb 2 3 + 2 := by
  classical
  have hlO := logb_natCast_nonneg Ocl.card
  have hlR := logb_natCast_nonneg Rest.card
  have hlE := logb_natCast_nonneg (Fintype.card E)
  have hl3 : 0 ≤ logb 2 (3 : ℝ) := logb_nonneg (by norm_num) (by norm_num)
  have hσO : 0 ≤ ∑ ω with lab ω ∈ Ocl, σ ω := sum_nonneg fun ω _ => hσ ω
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · simp only [univ_eq_empty, sum_empty, filter_empty, zero_mul, zero_add]
    linarith
  set nE : ℝ := (Fintype.card E : ℝ) with hnEdef
  have hnE : 1 ≤ nE := by
    simp only [nE]; exact_mod_cast Fintype.card_pos_iff.2 ⟨ext ω₀⟩
  set g : Lb → ℝ := fun b =>
    (if b ∈ Ord then fibMass σ lab b else 0) + (if b ∈ Ocl then 1 / (Ocl.card : ℝ) else 0)
      + (if b ∈ Rest then 1 / (Rest.card : ℝ) else 0) with hg
  set qc : Lb × E → ℝ := fun be => 1 / (3 * nE) * g be.1 with hqc
  set U := Ord ∪ Ocl ∪ Rest
  have hfib0 : ∀ b, 0 ≤ fibMass σ lab b := fun b => sum_nonneg fun ω _ => hσ ω
  have hg0 : ∀ b, 0 ≤ g b := fun b => by
    simp only [hg]
    have := hfib0 b
    split_ifs <;> positivity
  have hT : ∀ ω, (lab ω, ext ω) ∈ U ×ˢ (univ : Finset E) := fun ω => by
    simp only [mem_product, mem_univ, and_true, U, mem_union]
    rcases hcover ω with h | h | h <;> tauto
  have hgU : ∑ b ∈ U, g b ≤ 3 := by
    simp only [hg, sum_add_distrib]
    have h1 := sum_ite_fib_le σ hσ lab U Ord
    have h2 := sum_ite_card_le_one U Ocl
    have h3 := sum_ite_card_le_one U Rest
    linarith
  have hq1 : ∑ be ∈ U ×ˢ (univ : Finset E), qc be ≤ 1 := by
    rw [sum_product]
    simp only [hqc, sum_const, card_univ, nsmul_eq_mul]
    calc ∑ b ∈ U, (Fintype.card E : ℝ) * (1 / (3 * nE) * g b) = (1 / 3) * ∑ b ∈ U, g b := by
          rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
          rw [← hnEdef]; field_simp
      _ ≤ 1 := by linarith
  have hq0 : ∀ be ∈ U ×ˢ (univ : Finset E), 0 ≤ qc be := fun be _ => by
    simp only [hqc]; have := hg0 be.1; positivity
  -- the code length
  have hlen : ∀ ω, 0 < σ ω → 0 < qc (lab ω, ext ω) ∧
      -logb 2 (qc (lab ω, ext ω)) ≤ logb 2 3 + logb 2 nE +
        (if lab ω ∈ Ord then -logb 2 (fibMass σ lab (lab ω))
          else if lab ω ∈ Ocl then logb 2 Ocl.card else logb 2 Rest.card) := by
    intro ω hp
    have hfibω : 0 < fibMass σ lab (lab ω) :=
      lt_of_lt_of_le hp (single_le_sum (f := σ) (fun ω' _ => hσ ω')
        (mem_filter.2 ⟨mem_univ ω, rfl⟩))
    -- a positive lower bound for g (lab ω)
    obtain ⟨m, hm, hmg, hmlen⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ g (lab ω) ∧
        -logb 2 m = (if lab ω ∈ Ord then -logb 2 (fibMass σ lab (lab ω))
          else if lab ω ∈ Ocl then logb 2 Ocl.card else logb 2 Rest.card) := by
      have hO2 : 0 ≤ (if lab ω ∈ Ocl then 1 / (Ocl.card : ℝ) else 0) := by split_ifs <;> positivity
      have hR2 : 0 ≤ (if lab ω ∈ Rest then 1 / (Rest.card : ℝ) else 0) := by
        split_ifs <;> positivity
      have hF2 : 0 ≤ (if lab ω ∈ Ord then fibMass σ lab (lab ω) else 0) := by
        split_ifs <;> first | exact hfib0 _ | exact le_rfl
      by_cases h1 : lab ω ∈ Ord
      · refine ⟨fibMass σ lab (lab ω), hfibω, ?_, by simp [h1]⟩
        simp only [hg, if_pos h1]; linarith
      by_cases h2 : lab ω ∈ Ocl
      · have hc : (0 : ℝ) < Ocl.card := by exact_mod_cast card_pos.2 ⟨_, h2⟩
        refine ⟨1 / (Ocl.card : ℝ), by positivity, ?_, ?_⟩
        · simp only [hg, if_pos h2]; linarith
        · simp only [if_neg h1, if_pos h2]
          rw [one_div, logb_inv, neg_neg]
      · have h3 : lab ω ∈ Rest := by rcases hcover ω with h | h | h <;> tauto
        have hc : (0 : ℝ) < Rest.card := by exact_mod_cast card_pos.2 ⟨_, h3⟩
        refine ⟨1 / (Rest.card : ℝ), by positivity, ?_, ?_⟩
        · simp only [hg, if_pos h3]; linarith
        · simp only [if_neg h1, if_neg h2]
          rw [one_div, logb_inv, neg_neg]
    have hgpos : 0 < g (lab ω) := lt_of_lt_of_le hm hmg
    have hqpos : 0 < qc (lab ω, ext ω) := by simp only [hqc]; positivity
    refine ⟨hqpos, ?_⟩
    have hmono := logb_le_logb_of_le (b := 2) (by norm_num) hm hmg
    simp only [hqc]
    rw [logb_mul (by positivity) hgpos.ne', one_div, logb_inv, logb_mul (by norm_num) (by positivity)]
    linarith
  have hcode := info_le_code σ hσ (fun ω => (lab ω, ext ω)) (U ×ˢ univ) hT qc hq0 hq1
    (fun ω hp => (hlen ω hp).1)
  -- bound the expected code length
  have hterm : ∀ ω, σ ω * (-logb 2 (qc (lab ω, ext ω))) ≤
      σ ω * (logb 2 3 + logb 2 nE) +
        ((if lab ω ∈ Ord then σ ω * (-logb 2 (fibMass σ lab (lab ω))) else 0)
          + (if lab ω ∈ Ocl then σ ω * logb 2 Ocl.card else 0) + σ ω * logb 2 Rest.card) := by
    intro ω
    rcases (hσ ω).eq_or_lt with h0 | hp
    · rw [← h0]; simp
    have := mul_le_mul_of_nonneg_left (hlen ω hp).2 (hσ ω)
    have hσR := mul_nonneg (hσ ω) hlR
    have hσO' := mul_nonneg (hσ ω) hlO
    by_cases h1 : lab ω ∈ Ord
    · simp only [if_pos h1] at this ⊢
      split_ifs <;> nlinarith
    · by_cases h2 : lab ω ∈ Ocl
      · simp only [if_neg h1, if_pos h2] at this ⊢
        nlinarith
      · simp only [if_neg h1, if_neg h2] at this ⊢
        nlinarith
  have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hterm ω
  simp only [sum_add_distrib, ← sum_mul] at hsum
  rw [← sum_filter, ← sum_filter, ← sum_mul] at hsum
  have hA : (∑ ω, σ ω) * (logb 2 3 + logb 2 nE) ≤ logb 2 3 + logb 2 nE := by
    have : 0 ≤ logb 2 3 + logb 2 nE := by rw [hnEdef]; linarith
    nlinarith [sum_nonneg fun ω (_ : ω ∈ univ) => hσ ω]
  have hB : (∑ ω, σ ω) * logb 2 Rest.card ≤ logb 2 Rest.card := by
    nlinarith [sum_nonneg fun ω (_ : ω ∈ univ) => hσ ω]
  simp only [fibMass] at hcode hsum ⊢
  rw [hnEdef] at hA hsum
  linarith

/-- (6.1) summed over the selected segments: E z ≤ M + 𝒟 + O(𝒩), with 𝒟 = E Σ_O D.  For each
selected segment instance i (weight w i), the local bound reads
z_i ≤ M_i + PO_i log₂ n_i + c with n_i ≤ C_O 2^{D_i} classes, PO_i the probability of an
O-leaf; c collects the selection bit, the extra layers and the remaining labels.  The class
count hnO holds with C_O = 2 by O_classes_card (terminal heavy nodes). -/
theorem eq6_1 {ι : Type*} (S : Finset ι) (w zi Mi POi Di nO : ι → ℝ) (c CO C7 N : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hPO : ∀ i ∈ S, 0 ≤ POi i ∧ POi i ≤ 1) (hCO : 0 < CO)
    (hc : 0 ≤ c) (hnO : ∀ i ∈ S, 0 < nO i ∧ nO i ≤ CO * (2 : ℝ) ^ Di i)
    (hloc : ∀ i ∈ S, zi i ≤ Mi i + POi i * logb 2 (nO i) + c)
    (hN : ∑ i ∈ S, w i ≤ C7 * N) :
    ∑ i ∈ S, w i * zi i ≤ ∑ i ∈ S, w i * Mi i + ∑ i ∈ S, w i * (POi i * Di i)
      + (|logb 2 CO| + c) * (C7 * N) := by
  have hterm : ∀ i ∈ S, w i * zi i ≤ w i * Mi i + w i * (POi i * Di i) +
      (|logb 2 CO| + c) * w i := by
    intro i hi
    obtain ⟨hn0, hn1⟩ := hnO i hi
    have hlog : logb 2 (nO i) ≤ logb 2 CO + Di i := by
      have := logb_le_logb_of_le (b := 2) (by norm_num) hn0 hn1
      rwa [logb_mul hCO.ne' (by positivity), logb_rpow (by norm_num) (by norm_num)] at this
    obtain ⟨hp0, hp1⟩ := hPO i hi
    have h1 : POi i * logb 2 (nO i) ≤ POi i * Di i + |logb 2 CO| := by
      have := mul_le_mul_of_nonneg_left hlog hp0
      have : POi i * logb 2 CO ≤ |logb 2 CO| := by
        calc POi i * logb 2 CO ≤ POi i * |logb 2 CO| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hp0
          _ ≤ 1 * |logb 2 CO| := mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
          _ = |logb 2 CO| := one_mul _
      nlinarith
    have := mul_le_mul_of_nonneg_left (hloc i hi) (hw i hi)
    have := mul_le_mul_of_nonneg_left h1 (hw i hi)
    nlinarith
  have hs := sum_le_sum hterm
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hs
  have : (|logb 2 CO| + c) * ∑ i ∈ S, w i ≤ (|logb 2 CO| + c) * (C7 * N) :=
    mul_le_mul_of_nonneg_left hN (by positivity)
  linarith

/-- (6.1), second part: M ≤ C C₇ W_*, since an ordinary leaf has M ≤ C D. -/
theorem eq6_1_M {ι : Type*} (S : Finset ι) (w Mi Di : ι → ℝ) (C C7 W : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hC : 0 ≤ C) (hM : ∀ i ∈ S, Mi i ≤ C * Di i)
    (hD : ∑ i ∈ S, w i * Di i ≤ C7 * W) :
    ∑ i ∈ S, w i * Mi i ≤ C * C7 * W := by
  calc ∑ i ∈ S, w i * Mi i ≤ ∑ i ∈ S, C * (w i * Di i) :=
        sum_le_sum fun i hi => by nlinarith [hM i hi, hw i hi]
    _ = C * ∑ i ∈ S, w i * Di i := by rw [mul_sum]
    _ ≤ C * (C7 * W) := mul_le_mul_of_nonneg_left hD hC
    _ = C * C7 * W := by ring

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

/-- A spatial step only uses r_new ≤ C₈ r_old: its cost is at least -log₂ C₈. -/
theorem space_step (rold rnew C8 : ℝ) (hn : 0 < rnew) (hC8 : 0 < C8) (h : rnew ≤ C8 * rold) :
    -logb 2 C8 ≤ logb 2 (rold / rnew) := by
  have ho : 0 < rold := by
    by_contra hc; push Not at hc; nlinarith
  have : 1 / C8 ≤ rold / rnew := by
    rw [div_le_div_iff₀ hC8 hn]; linarith
  have hm := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) this
  rwa [one_div, logb_inv] at hm

/-- (6.8), first part (before the extra term): the angular steps (eq6_8_cells with no improvement),
the vertical steps (eq5_4_vert) and the spatial steps (space_step) add up along the path to at
most E[-log r_f] (telescope_cost), which (6.2) bounds by d E(t+v+z):
  d_q E t + E v - O(𝒩) ≤ E[-log r_f]  and  β E v ≤ (d - d_q) E t + d E z + O(𝒩) + e_{6.2}. -/
theorem eq6_8_first (d dq Et Ev Ez Erf Ang Vert Space eA eV eS e6_2 : ℝ)
    (htele : Ang + Vert + Space ≤ Erf) (hA : dq * Et - eA ≤ Ang) (hV : Ev - eV ≤ Vert)
    (hS : -eS ≤ Space) (h24 : Erf ≤ d * (Et + Ev + Ez) + e6_2) :
    dq * Et + Ev - (eA + eV + eS) ≤ Erf ∧
      (1 - d) * Ev ≤ (d - dq) * Et + d * Ez + (eA + eV + eS) + e6_2 := by
  constructor <;> nlinarith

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

/-- §6.4: the expected number of selected segments is at least g₀𝒩 and D is independent of
the selection, so ℳ + 𝒟 ≥ g₀ W_* - o(W_*).  On a selected
segment instance i the leaf is ordinary (probability Pord, and there M ≥ D), an O-leaf
(probability PO, counted in 𝒟) or an indivisible heavy atom (probability Pat); hence
ℳ + 𝒟 ≥ E Σ_sel D - D_max E #(heavy atoms). -/
theorem thm2_2_lower_MD {ι : Type*} (S : Finset ι) (w Mi Pord POi Pat Di : ι → ℝ) (g0 W Dmax eat : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hsum : ∀ i ∈ S, Pord i + POi i + Pat i = 1)
    (hPat : ∀ i ∈ S, 0 ≤ Pat i) (hDm : ∀ i ∈ S, Di i ≤ Dmax)
    (hM : ∀ i ∈ S, Pord i * Di i ≤ Mi i)
    (hsel : g0 * W ≤ ∑ i ∈ S, w i * Di i) (hat : Dmax * ∑ i ∈ S, w i * Pat i ≤ eat) :
    g0 * W - eat ≤ ∑ i ∈ S, w i * Mi i + ∑ i ∈ S, w i * (POi i * Di i) := by
  have hterm : ∀ i ∈ S, w i * Di i - Dmax * (w i * Pat i) ≤ w i * Mi i + w i * (POi i * Di i) := by
    intro i hi
    have h1 : Di i = Pord i * Di i + POi i * Di i + Pat i * Di i := by
      have := hsum i hi; calc Di i = (Pord i + POi i + Pat i) * Di i := by rw [this, one_mul]
        _ = _ := by ring
    have h2 : Pat i * Di i ≤ Pat i * Dmax := mul_le_mul_of_nonneg_left (hDm i hi) (hPat i hi)
    have h3 := mul_le_mul_of_nonneg_left (hM i hi) (hw i hi)
    have h4 := mul_le_mul_of_nonneg_left h2 (hw i hi)
    have h5 : w i * Di i = w i * (Pord i * Di i) + w i * (POi i * Di i) + w i * (Pat i * Di i) := by
      conv_lhs => rw [h1]
      ring
    have h6 : w i * (Pat i * Dmax) = Dmax * (w i * Pat i) := by ring
    linarith
  have hs := sum_le_sum hterm
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib] at hs
  linarith

/-- The ratio W_* / L in §6.1: with D_h = δ K 2^{-h} (h < R), Z = Σ_h 1/D_h and D̄ = R / Z,
W_* = D̄ 𝒩 = D̄ L / K equals R δ L / (2^R - 1), a fixed positive multiple of L
(D̄/K is a fixed positive number). -/
theorem Wstar_eq (R : ℕ) (hR : 1 ≤ R) (δ K L : ℝ) (hδ : 0 < δ) (hK : 0 < K) :
    (R / ∑ h ∈ range R, 1 / (δ * K / 2 ^ h)) * (L / K) = R * δ * L / (2 ^ R - 1) := by
  have hZ : ∑ h ∈ range R, 1 / (δ * K / 2 ^ h) = (2 ^ R - 1) / (δ * K) := by
    have : ∀ h ∈ range R, 1 / (δ * K / (2 : ℝ) ^ h) = (2 : ℝ) ^ h / (δ * K) := fun h _ => by
      field_simp
    rw [sum_congr rfl this, ← sum_div, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    ring
  have h2R : (1 : ℝ) < 2 ^ R := one_lt_pow₀ (by norm_num) (by omega)
  rw [hZ]
  field_simp

end Halving.LowerBound
