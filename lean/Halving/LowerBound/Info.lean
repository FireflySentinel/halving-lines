module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Field

/-!
# Finite information inequalities (base-2 logarithms)

Used in Lemma 5.3, §6.4 of the paper:
* the Gibbs inequality in the unnormalised form (the first half of (2.5));
* "expected information ≤ expected code length" for sub-probability codes;
* the Kraft inequality for prefix-free sets of words with sub-stochastic branch weights;
* the per-split cost bound obtained from a power sum bound such as (5.1) or (5.4).
-/

@[expose] public section

namespace Halving.LowerBound

open Finset Real

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos one_lt_two

lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [one_div, Real.log_inv] at h
  norm_num at h ⊢
  linarith

/-- Termwise Gibbs inequality: p log₂(q/p) ≤ (q - p) / ln 2. -/
lemma gibbs_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p → 0 < q) :
    p * logb 2 (q / p) ≤ (q - p) / Real.log 2 := by
  rcases hp.eq_or_lt with h | h
  · subst h
    simp only [zero_mul, sub_zero]
    exact div_nonneg hq log_two_pos'.le
  · have hq' := hpq h
    have hx : 0 < q / p := div_pos hq' h
    have hlog := Real.log_le_sub_one_of_pos hx
    rw [logb, ← mul_div_assoc, div_le_div_iff_of_pos_right log_two_pos']
    calc p * Real.log (q / p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left hlog hp
      _ = q - p := by field_simp

/-- Gibbs inequality (unnormalised form). -/
theorem gibbs {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hpq : ∀ i ∈ s, 0 < p i → 0 < q i) :
    ∑ i ∈ s, p i * logb 2 (q i / p i) ≤ (∑ i ∈ s, q i - ∑ i ∈ s, p i) / Real.log 2 := by
  rw [← sum_sub_distrib, sum_div]
  exact sum_le_sum fun i hi => gibbs_term (hp i hi) (hq i hi) (hpq i hi)

/-- p log₂ (q / p) = p log₂ q + p (-log₂ p) whenever q ≠ 0. -/
lemma mul_logb_div {p q : ℝ} (hq : q ≠ 0) :
    p * logb 2 (q / p) = p * logb 2 q + p * (-logb 2 p) := by
  rcases eq_or_ne p 0 with h | h
  · simp [h]
  · rw [logb_div hq h]; ring

/-- -x log₂ x ≤ 2 for x ≥ 0. -/
lemma negMulLogb_le_two {x : ℝ} (h0 : 0 ≤ x) : x * (-logb 2 x) ≤ 2 := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  · have hl : Real.log (1 / x) ≤ 1 / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [one_div, Real.log_inv] at hl
    have key : x * (-Real.log x) ≤ 1 := by
      have : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left hl h.le
      rw [mul_sub, mul_inv_cancel₀ h.ne', mul_one] at this; linarith
    have e : x * (-logb 2 x) = (x * (-Real.log x)) / Real.log 2 := by rw [logb]; ring
    rw [e, div_le_iff₀ log_two_pos']
    linarith [log_two_ge_half]

/-! ### Expected information and codes -/

/-- Mass of the fibre of a labelling. -/
noncomputable def fibMass {Ω β : Type*} [Fintype Ω] [DecidableEq β] (σ : Ω → ℝ) (L : Ω → β)
    (b : β) : ℝ :=
  ∑ ω with L ω = b, σ ω

lemma sum_eq_sum_fib {Ω β : Type*} [Fintype Ω] [DecidableEq β] (σ : Ω → ℝ) (L : Ω → β)
    (T : Finset β) (hT : ∀ ω, L ω ∈ T) (g : β → ℝ) :
    ∑ ω, σ ω * g (L ω) = ∑ b ∈ T, fibMass σ L b * g b := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := T) (g := L) (fun ω _ => hT ω)]
  refine sum_congr rfl fun b _ => ?_
  rw [fibMass, sum_mul]
  refine sum_congr rfl fun ω hω => ?_
  rw [(mem_filter.1 hω).2]

/-- Expected information of a labelling is at most the expected length of any
sub-probability code (Gibbs), up to the additive constant 2. -/
theorem info_le_code {Ω β : Type*} [Fintype Ω] [DecidableEq β] (σ : Ω → ℝ)
    (hσ : ∀ ω, 0 ≤ σ ω) (L : Ω → β) (T : Finset β) (hT : ∀ ω, L ω ∈ T)
    (q : β → ℝ) (hq0 : ∀ b ∈ T, 0 ≤ q b) (hq1 : ∑ b ∈ T, q b ≤ 1)
    (hqpos : ∀ ω, 0 < σ ω → 0 < q (L ω)) :
    ∑ ω, σ ω * (-logb 2 (fibMass σ L (L ω))) ≤ ∑ ω, σ ω * (-logb 2 (q (L ω))) + 2 := by
  have hfib0 : ∀ b, 0 ≤ fibMass σ L b := fun b => sum_nonneg fun ω _ => hσ ω
  rw [sum_eq_sum_fib σ L T hT (fun b => -logb 2 (fibMass σ L b)),
    sum_eq_sum_fib σ L T hT (fun b => -logb 2 (q b))]
  have hpq : ∀ b ∈ T, 0 < fibMass σ L b → 0 < q b := by
    intro b _ hb
    by_contra hneg
    have : fibMass σ L b ≤ 0 := by
      apply sum_nonpos
      intro ω hω
      have hLb : L ω = b := (mem_filter.1 hω).2
      by_contra hpos
      exact hneg (hLb ▸ hqpos ω (lt_of_not_ge hpos))
    linarith
  have hg := gibbs T (fibMass σ L) q (fun b _ => hfib0 b) hq0 hpq
  have hsplit : ∀ b ∈ T, fibMass σ L b * logb 2 (q b / fibMass σ L b) =
      fibMass σ L b * logb 2 (q b) + fibMass σ L b * (-logb 2 (fibMass σ L b)) := by
    intro b hb
    rcases eq_or_ne (q b) 0 with h | h
    · have h0 : fibMass σ L b = 0 := by
        by_contra hne
        have := hpq b hb (lt_of_le_of_ne (hfib0 b) (Ne.symm hne))
        linarith
      simp [h0]
    · exact mul_logb_div h
  rw [sum_congr rfl hsplit, sum_add_distrib] at hg
  have hbound : (∑ b ∈ T, q b - ∑ b ∈ T, fibMass σ L b) / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ log_two_pos']
    have : 0 ≤ ∑ b ∈ T, fibMass σ L b := sum_nonneg fun b _ => hfib0 b
    nlinarith [log_two_ge_half]
  have e2 : ∑ b ∈ T, fibMass σ L b * -logb 2 (q b) =
      -∑ b ∈ T, fibMass σ L b * logb 2 (q b) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun b _ => by ring
  linarith

/-! ### Kraft inequality for prefix-free sets -/

/-- Weight of the word l read after the prefix acc: the product of the branch weights. -/
noncomputable def wt {α : Type*} (w : List α → α → ℝ) : List α → List α → ℝ
  | _, [] => 1
  | acc, a :: l => w acc a * wt w (acc ++ [a]) l

lemma wt_append {α : Type*} (w : List α → α → ℝ) (acc l₁ l₂ : List α) :
    wt w acc (l₁ ++ l₂) = wt w acc l₁ * wt w (acc ++ l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => simp [wt]
  | cons a l ih => simp [wt, ih, mul_assoc]

lemma wt_singleton {α : Type*} (w : List α → α → ℝ) (acc : List α) (a : α) :
    wt w acc [a] = w acc a := by simp [wt]

lemma wt_nonneg {α : Type*} (w : List α → α → ℝ) (hw : ∀ s a, 0 ≤ w s a) :
    ∀ acc l, 0 ≤ wt w acc l := by
  intro acc l
  induction l generalizing acc with
  | nil => simp [wt]
  | cons a l ih => simp only [wt]; exact mul_nonneg (hw _ _) (ih _)

theorem kraft_aux {α : Type*} [Fintype α] [DecidableEq α] (w : List α → α → ℝ)
    (hw0 : ∀ s a, 0 ≤ w s a) (hw1 : ∀ s, ∑ a, w s a ≤ 1) :
    ∀ (n : ℕ) (s : List α) (T : Finset (List α)),
      (∀ t ∈ T, s <+: t ∧ t.length ≤ s.length + n) →
      (∀ t ∈ T, ∀ t' ∈ T, t <+: t' → t = t') →
      ∑ t ∈ T, wt w [] t ≤ wt w [] s := by
  have hnn := wt_nonneg w hw0
  intro n
  induction n with
  | zero =>
    intro s T hT _
    have hsub : T ⊆ {s} := by
      intro t ht
      rw [mem_singleton]
      have h1 := (hT t ht).1
      exact (h1.eq_of_length (by have := (hT t ht).2; have := h1.length_le; omega)).symm
    calc ∑ t ∈ T, wt w [] t ≤ ∑ t ∈ ({s} : Finset _), wt w [] t :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hnn _ _)
      _ = wt w [] s := sum_singleton _ _
  | succ n ih =>
    intro s T hT hpf
    by_cases hs : s ∈ T
    · have hsub : T ⊆ {s} := by
        intro t ht
        rw [mem_singleton]
        exact (hpf s hs t ht (hT t ht).1).symm
      calc ∑ t ∈ T, wt w [] t ≤ ∑ t ∈ ({s} : Finset _), wt w [] t :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hnn _ _)
        _ = wt w [] s := sum_singleton _ _
    · have hlong : ∀ t ∈ T, s.length < t.length := by
        intro t ht
        rcases (hT t ht).1.length_le.lt_or_eq with h | h
        · exact h
        · exact absurd ((hT t ht).1.eq_of_length h ▸ ht) hs
      have htake : ∀ t ∈ T, t.take s.length = s := fun t ht =>
        (List.prefix_iff_eq_take.1 (hT t ht).1).symm
      let key : List α → Option α := fun t => t[s.length]?
      rw [← sum_fiberwise_of_maps_to (s := T) (t := univ) (g := key) (fun _ _ => mem_univ _)]
      rw [Fintype.sum_option]
      have hnone : ∑ t ∈ T with key t = none, wt w [] t = 0 := by
        apply sum_eq_zero
        intro t ht
        rw [mem_filter] at ht
        have := hlong t ht.1
        simp [key, List.getElem?_eq_getElem this] at ht
      rw [hnone, zero_add]
      calc ∑ a, ∑ t ∈ T with key t = some a, wt w [] t
          ≤ ∑ a, wt w [] (s ++ [a]) := by
            apply sum_le_sum
            intro a _
            apply ih (s ++ [a])
            · intro t ht
              rw [mem_filter] at ht
              refine ⟨?_, ?_⟩
              · rw [List.prefix_iff_eq_take]
                simp only [List.length_append, List.length_singleton]
                rw [List.take_add_one, htake t ht.1]
                simp only [key] at ht
                rw [ht.2]
                rfl
              · have := (hT t ht.1).2
                simp only [List.length_append, List.length_singleton]
                omega
            · intro t ht t' ht' h
              exact hpf t (mem_filter.1 ht).1 t' (mem_filter.1 ht').1 h
        _ = wt w [] s * ∑ a, w s a := by
            rw [mul_sum]
            refine sum_congr rfl fun a _ => ?_
            rw [wt_append, wt_singleton]
            simp
        _ ≤ wt w [] s := by
            have := hnn [] s
            calc wt w [] s * ∑ a, w s a ≤ wt w [] s * 1 :=
                  mul_le_mul_of_nonneg_left (hw1 s) this
              _ = wt w [] s := mul_one _

/-- Kraft inequality: a prefix-free finite set of words has total weight at most 1. -/
theorem kraft {α : Type*} [Fintype α] [DecidableEq α] (w : List α → α → ℝ)
    (hw0 : ∀ s a, 0 ≤ w s a) (hw1 : ∀ s, ∑ a, w s a ≤ 1) (T : Finset (List α))
    (hpf : ∀ t ∈ T, ∀ t' ∈ T, t <+: t' → t = t') :
    ∑ t ∈ T, wt w [] t ≤ 1 := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ t ∈ T, t.length ≤ n :=
    ⟨T.sup List.length, fun t ht => le_sup (f := List.length) ht⟩
  have := kraft_aux w hw0 hw1 n [] T
    (fun t ht => ⟨List.nil_prefix, by simpa using hn t ht⟩) hpf
  simpa [wt] using this

/-! ### Cost of one split from a power-sum bound such as (5.1) or (5.4) -/

/-- If Σ_J r_J^q ≤ C_q r_I^q, then for every probability vector π on the cells,
Σ π_J log₂ (r_I / r_J) ≥ (1/q) H(π) - (1/q) log₂ C_q.  This is the combination of (5.1)
(or (5.4), with q = 1) and (2.5) used at every split in §6.4. -/
theorem split_cost {ι : Type*} (s : Finset ι) (pr r : ι → ℝ) (rI Cq q : ℝ) (hq : 0 < q)
    (hrI : 0 < rI) (hCq : 0 < Cq) (hpr0 : ∀ j ∈ s, 0 ≤ pr j) (hpr1 : ∑ j ∈ s, pr j = 1)
    (hr0 : ∀ j ∈ s, 0 ≤ r j) (hrpos : ∀ j ∈ s, 0 < pr j → 0 < r j)
    (hpow : ∑ j ∈ s, r j ^ q ≤ Cq * rI ^ q) :
    (1 / q) * ∑ j ∈ s, pr j * (-logb 2 (pr j)) - (1 / q) * logb 2 Cq
      ≤ ∑ j ∈ s, pr j * logb 2 (rI / r j) := by
  have hden : 0 < Cq * rI ^ q := mul_pos hCq (rpow_pos_of_pos hrI q)
  set wq : ι → ℝ := fun j => r j ^ q / (Cq * rI ^ q) with hwq
  have hwq0 : ∀ j ∈ s, 0 ≤ wq j := fun j hj => div_nonneg (rpow_nonneg (hr0 j hj) q) hden.le
  have hwqpos : ∀ j ∈ s, 0 < pr j → 0 < wq j := fun j hj hp =>
    div_pos (rpow_pos_of_pos (hrpos j hj hp) q) hden
  have hg := gibbs s pr wq hpr0 hwq0 hwqpos
  have hsumw : ∑ j ∈ s, wq j ≤ 1 := by
    rw [hwq, ← sum_div, div_le_one hden]; exact hpow
  have hident : ∀ j ∈ s, pr j * logb 2 (wq j / pr j) =
      -q * (pr j * logb 2 (rI / r j)) - pr j * logb 2 Cq + pr j * (-logb 2 (pr j)) := by
    intro j hj
    rcases (hpr0 j hj).eq_or_lt with h | h
    · rw [← h]; simp
    · have hr := hrpos j hj h
      have hlog : Real.log (wq j / pr j) =
          q * Real.log (r j) - Real.log Cq - q * Real.log rI - Real.log (pr j) := by
        rw [hwq]
        simp only
        rw [Real.log_div (by positivity) h.ne', Real.log_div (by positivity) hden.ne',
          Real.log_mul hCq.ne' (by positivity), Real.log_rpow hr, Real.log_rpow hrI]
        ring
      simp only [logb]
      rw [hlog, Real.log_div hrI.ne' hr.ne']
      field_simp
      ring
  rw [sum_congr rfl hident, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hpr1] at hg
  have hle : (∑ j ∈ s, wq j - 1) / Real.log 2 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ log_two_pos'.le
    linarith
  have key : ∑ j ∈ s, pr j * (-logb 2 (pr j)) - logb 2 Cq ≤
      q * ∑ j ∈ s, pr j * logb 2 (rI / r j) := by linarith
  rw [← mul_sub, div_mul_eq_mul_div, one_mul, div_le_iff₀ hq]
  linarith

end Halving.LowerBound
