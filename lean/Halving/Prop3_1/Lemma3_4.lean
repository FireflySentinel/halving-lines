module

public import Halving.Prop3_1.Defs

/-!
# Lemma 3.4 (`lem:likelihood`)

Both parts are the per-segment exception counts of `Likelihood` (`Likelihood.sep_exceptions_per_segment`,
`Likelihood.ratio_exceptions_per_segment`) for the partitions of §3.3: `(S_i, X_j, T)` with
`T = [Z_i]_{2^{B-i-j}}`, refined by `(P, S_i)`, and `G_j = (S_k, X_j, [Z_k]_{2^{c/2} h})`, refined by
`(P, S_k)`.  The positions are counted through the major cells (at most `K` along every path).
Auxiliary statements are in the namespace `Halving.Prop3_1.L34`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Prop3_1

open Finset

variable {Ω ρ : Type} [Fintype Ω] [DecidableEq ρ]

namespace L34

/-! ### Dyadic cells as natural numbers -/

theorem ccell_div (j d : ℕ) (t : ℝ) : ccell j t = ccell (j + d) t / 2 ^ d := by
  unfold ccell
  split_ifs with h
  · unfold Covariance.dcell
    have ha : 0 ≤ ⌊(2 : ℝ) ^ (j + d) * t⌋ := Int.floor_nonneg.2 (mul_nonneg (by positivity) h.1)
    have e : (2 : ℝ) ^ j * t = (2 : ℝ) ^ (j + d) * t / ((2 ^ d : ℕ) : ℝ) := by
      push_cast; rw [pow_add]; field_simp
    rw [e, Int.floor_div_natCast]
    have h1 : ((⌊(2 : ℝ) ^ (j + d) * t⌋ / ((2 ^ d : ℕ) : ℤ)).toNat : ℤ) =
        ⌊(2 : ℝ) ^ (j + d) * t⌋ / ((2 ^ d : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.ediv_nonneg ha (by positivity))
    have h2 : ((⌊(2 : ℝ) ^ (j + d) * t⌋.toNat / 2 ^ d : ℕ) : ℤ) =
        ⌊(2 : ℝ) ^ (j + d) * t⌋ / ((2 ^ d : ℕ) : ℤ) := by
      rw [Int.natCast_div, Int.toNat_of_nonneg ha]
    exact_mod_cast h1.trans h2.symm
  · simp

theorem ccell_cast {j : ℕ} {t : ℝ} (h : 0 ≤ t ∧ t < 1) : ((ccell j t : ℕ) : ℤ) = Covariance.dcell j t := by
  unfold ccell
  rw [if_pos h]
  exact Int.toNat_of_nonneg (Int.floor_nonneg.2 (mul_nonneg (by positivity) h.1))

theorem ccell_nest {j : ℕ} {t t' : ℝ} (h : ccell (j + 1) t = ccell (j + 1) t') :
    ccell j t = ccell j t' := by
  rw [ccell_div j 1 t, ccell_div j 1 t', h]

theorem gc_nest {t : ℝ} {k : ℤ} {v v' : ℝ} (h : gc t (k - 1) v = gc t (k - 1) v') :
    gc t k v = gc t k v' := by
  unfold gc at *
  have := Covariance.gcell_mono (by positivity : (0 : ℝ) < 2 ^ (k - 1)) h 1
  have e : (2 : ℝ) ^ (1 : ℕ) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
    rw [pow_one, mul_comm, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
  rw [e] at this
  exact this

/-! ### The partitions -/

section Labels

variable {σ : Ω → ℝ} {P : Ω → ρ} {x y S : Ω → ℝ} {n : Ω → ℕ} {major : ℕ → ℤ → Prop} {K : ℕ}
  (hH : Hyp σ P x y S n major K)

include hH in
theorem massJ_true : Likelihood.mass σ (fun _ => True) = 1 := by
  unfold Likelihood.mass Likelihood.ex Likelihood.ind
  simp only [if_true, mul_one]
  exact hH.total

include hH in
theorem dcell_eq_Sn (i : ℕ) (f : Ω) : Covariance.dcell i (S f) = (Sn S i f : ℤ) := by
  unfold Sn
  rw [ccell_cast (hH.S_mem f)]

include hH in
theorem scell_of_Sn {i : ℕ} {f f' : Ω} (h : Sn S i f = Sn S i f') :
    scell S i f = scell S i f' := by
  unfold scell
  rw [dcell_eq_Sn hH, dcell_eq_Sn hH, h]

theorem lV_nest (θZ : ℕ → ℝ) (B i j : ℕ) {f f' : Ω}
    (h : lV x y S θZ B i (j + 1) f = lV x y S θZ B i (j + 1) f') :
    lV x y S θZ B i j f = lV x y S θZ B i j f' := by
  unfold lV Xn at *
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ccell_nest h2, ?_⟩
  have e : ((B : ℤ) - (i : ℤ) - ((j + 1 : ℕ) : ℤ)) = ((B : ℤ) - i - j) - 1 := by push_cast; ring
  rw [e] at h3
  exact gc_nest h3

theorem lR_nest (θZ : ℕ → ℝ) (B c k i j : ℕ) {f f' : Ω}
    (h : lR x y S θZ B c k i (j + 1) f = lR x y S θZ B c k i (j + 1) f') :
    lR x y S θZ B c k i j f = lR x y S θZ B c k i j f' := by
  unfold lR Xn at *
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ccell_nest h2, ?_⟩
  have e : ((B : ℤ) + ((c / 2 : ℕ) : ℤ) - (i : ℤ) - ((j + 1 : ℕ) : ℤ)) =
      ((B : ℤ) + ((c / 2 : ℕ) : ℤ) - i - j) - 1 := by push_cast; ring
  rw [e] at h3
  exact gc_nest h3

include hH in
theorem Zv_of_gPS {i : ℕ} {f f' : Ω} (h : gPS P S i f = gPS P S i f') :
    Zv x y S i f = Zv x y S i f' := by
  unfold gPS at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hP, hS⟩ := h
  obtain ⟨hx, hy⟩ := hH.xy_P f f' hP
  unfold Zv Covariance.Zfun Covariance.dleft
  rw [dcell_eq_Sn hH, dcell_eq_Sn hH, hS, hx, hy]

include hH in
theorem lV_of_gPS (θZ : ℕ → ℝ) (B : ℕ) {i : ℕ} (j : ℕ) {f f' : Ω}
    (h : gPS P S i f = gPS P S i f') : lV x y S θZ B i j f = lV x y S θZ B i j f' := by
  have hZ := Zv_of_gPS hH h
  unfold gPS at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hP, hS⟩ := h
  obtain ⟨hx, -⟩ := hH.xy_P f f' hP
  unfold lV Xn
  rw [hS, hx, hZ]

include hH in
theorem lR_of_gPS (θZ : ℕ → ℝ) (B c : ℕ) {k : ℕ} (i j : ℕ) {f f' : Ω}
    (h : gPS P S k f = gPS P S k f') : lR x y S θZ B c k i j f = lR x y S θZ B c k i j f' := by
  have hZ := Zv_of_gPS hH h
  unfold gPS at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hP, hS⟩ := h
  obtain ⟨hx, -⟩ := hH.xy_P f f' hP
  unfold lR Xn
  rw [hS, hx, hZ]

include hH in
/-- At most `K` major positions along every path. -/
theorem card_major (I : ℕ) (f : Ω) :
    (((range I).filter (fun i => major i (scell S i f))).card : ℝ) ≤ K := by
  have hsub : (range I).filter (fun i => major i (scell S i f)) ⊆
      (range (n f)).filter (fun i => major i (scell S i f)) := by
    intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨mem_range.2 (hH.major_lt f i hi.2), hi.2⟩
  exact_mod_cast (card_le_card hsub).trans (hH.major_K f)

/-- The angle cell `S_i` of the pair `p = (k, i)`, for `i ≤ k + B` (constant otherwise). -/
def sP (S : Ω → ℝ) (B : ℕ) (p : ℕ × ℕ) (f : Ω) : ℕ :=
  if p.2 ≤ p.1 + B then Sn S p.2 f else 0

theorem sP_eq {B k i : ℕ} (h : i ≤ k + B) : sP S B (k, i) = Sn S i := by
  funext f; simp only [sP, if_pos h]

theorem sP_vals (B : ℕ) (p : ℕ × ℕ) (f : Ω) :
    ∃ Tv : Finset ℕ, Tv.card ≤ 2 ^ B ∧ ∀ f', Sn S p.1 f' = Sn S p.1 f →
      sP S B p f' ∈ Tv := by
  by_cases hp : p.2 ≤ p.1 + B
  · have hS : ∀ f', Sn S p.1 f' = Sn S p.1 f → Sn S p.1 f' = Sn S p.1 f := fun f' h => h
    by_cases hle : p.2 ≤ p.1
    · refine ⟨{Sn S p.2 f}, by rw [card_singleton]; exact Nat.one_le_two_pow,
        fun f' hf' => ?_⟩
      have e : ∀ g, Sn S p.2 g = Sn S p.1 g / 2 ^ (p.1 - p.2) := by
        intro g; unfold Sn; rw [ccell_div p.2 (p.1 - p.2), Nat.add_sub_cancel' hle]
      simp only [sP, if_pos hp, mem_singleton, e f', e f, hS f' hf']
    · push Not at hle
      refine ⟨(range (2 ^ (p.2 - p.1))).image (fun t => 2 ^ (p.2 - p.1) * Sn S p.1 f + t),
        ?_, fun f' hf' => ?_⟩
      · exact card_image_le.trans (by
          rw [card_range]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
      · have e : Sn S p.1 f' = Sn S p.2 f' / 2 ^ (p.2 - p.1) := by
          unfold Sn; rw [ccell_div p.1 (p.2 - p.1), show p.1 + (p.2 - p.1) = p.2 by omega]
        simp only [sP, if_pos hp]
        rw [mem_image]
        refine ⟨Sn S p.2 f' % 2 ^ (p.2 - p.1), mem_range.2 (Nat.mod_lt _ (by positivity)), ?_⟩
        rw [← hS f' hf', e]
        exact Nat.div_add_mod _ _
  · refine ⟨{0}, by rw [card_singleton]; exact Nat.one_le_two_pow, fun f' _ => ?_⟩
    simp [sP, hp]

end Labels

/-- Counting through an injection into the positions where ¤R¤ holds. -/
theorem count_le {α ι : Type*} (s : Finset α) (I : Finset ι) (Q : α → Prop) (R : ι → Prop)
    {instQ : DecidablePred Q} {instR : DecidablePred R} (φ : α → ι)
    (hφ : ∀ a ∈ s, Q a → φ a ∈ I ∧ R (φ a))
    (hinj : ∀ a ∈ s, ∀ b ∈ s, Q a → Q b → φ a = φ b → a = b) :
    (((s.filter Q).card : ℕ) : ℝ) ≤ ∑ p ∈ I, (if R p then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole]
  exact_mod_cast card_le_card_of_injOn φ
    (fun a ha => by
      rw [Finset.mem_coe, mem_filter] at ha ⊢
      exact hφ a ha.1 ha.2)
    (fun a ha b hb hab => by
      rw [Finset.mem_coe, mem_filter] at ha hb
      exact hinj a ha.1 b hb.1 ha.2 hb.2 hab)

end L34

/-- **Lemma 3.4 (i)**: for any fixed `Z_i`-grid shifts, the expected number of good positions with
an angle separation failure is at most `2^{r₀+1} K ω/α` (`Likelihood.sep_exceptions_per_segment`). -/
theorem lemma3_4_i {σ : Ω → ℝ} {P : Ω → ρ} {x y S : Ω → ℝ} {n : Ω → ℕ} {major : ℕ → ℤ → Prop}
    {K : ℕ} (hH : Hyp σ P x y S n major K) {α γ ω : ℝ} (hα : 0 < α) (hω : 0 ≤ ω) (r0 : ℕ)
    (θZ : ℕ → ℝ) (B Nj Imax : ℕ) :
    ∑ f, σ f * (((range Imax).filter (fun i => good σ P S major α γ r0 i f ∧
      SepFail σ P x y S θZ B r0 Nj i α ω f)).card : ℝ) ≤ 2 ^ (r0 + 1) * K * (ω / α) := by
  have key := Likelihood.sep_exceptions_per_segment (range Imax) hH.nonneg
    (fun i j => lV x y S θZ B i j) (fun i j f f' h => L34.lV_nest θZ B i j h)
    (fun i => gPS P S i) (fun _ => Nj) (fun i j _ f f' h => L34.lV_of_gPS hH θZ B j h)
    (r0 + 1) (fun i => cand S r0 i) hα hω (fun i f => major i (scell S i f))
    (fun i f f' h => by
      have hS : Sn S i f = Sn S i f' := congrArg Prod.fst h
      simp only [L34.scell_of_Sn hH hS])
    (fun f => by
      convert L34.card_major hH Imax f using 3 <;> (ext i; simp only [Finset.mem_filter]))
  rw [L34.massJ_true hH, mul_one] at key
  refine le_trans ?_ key
  unfold Likelihood.mass Likelihood.ex
  rw [Finset.sum_comm]
  refine sum_le_sum fun f _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hH.nonneg f)
  unfold Likelihood.ind
  exact L34.count_le _ _ _ _ (fun i => i) (fun i hi h => ⟨hi, h.1.1, h.2⟩)
    (fun a _ b _ _ _ hab => hab)

/-- **Lemma 3.4 (ii)**: for any fixed `Z_i`-grid shifts, the expected number of positions `i` with
a major position in `[i-B, i)` and the ratio failure at the first one `k` is at most `27 K/B⁷`
(`Likelihood.ratio_exceptions_per_segment`). -/
theorem lemma3_4_ii {σ : Ω → ℝ} {P : Ω → ρ} {x y S : Ω → ℝ} {n : Ω → ℕ} {major : ℕ → ℤ → Prop}
    {K : ℕ} (hH : Hyp σ P x y S n major K) (θZ : ℕ → ℝ) (B c Nj Imax : ℕ) (hB : 1 ≤ B) :
    ∑ f, σ f * (((range Imax).filter (fun i => hasMajor S major B i f ∧
      RatFail σ P x y S θZ B c Nj (kOf S major B i f) i f)).card : ℝ) ≤ 27 * K / (B : ℝ) ^ 7 := by
  have hKc : ∀ f, (((range Imax ×ˢ range Imax).filter (fun p =>
      major p.1 (scell S p.1 f) ∧ p.1 < p.2 ∧ p.2 ≤ p.1 + B)).card : ℝ) ≤ 1 * K * B := by
    intro f
    have hN : ((range Imax ×ˢ range Imax).filter (fun p =>
        major p.1 (scell S p.1 f) ∧ p.1 < p.2 ∧ p.2 ≤ p.1 + B)).card ≤
        ((range Imax).filter (fun k => major k (scell S k f))).card * B := by
      rw [Finset.card_filter, Finset.sum_product, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : major k (scell S k f)
      · rw [if_pos hk, one_mul]
        calc ∑ i ∈ range Imax, (if major (k, i).1 (scell S (k, i).1 f) ∧
              (k, i).1 < (k, i).2 ∧ (k, i).2 ≤ (k, i).1 + B then 1 else 0)
            ≤ ∑ i ∈ range Imax, (if k < i ∧ i ≤ k + B then 1 else 0) :=
              sum_le_sum fun i _ => by
                by_cases h1 : k < i ∧ i ≤ k + B
                · rw [if_pos h1]; split_ifs <;> omega
                · rw [if_neg h1, if_neg (fun h => h1 h.2)]
          _ = ((range Imax).filter (fun i => k < i ∧ i ≤ k + B)).card := (card_filter _ _).symm
          _ ≤ (Ioc k (k + B)).card := card_le_card (fun i hi => by
              rw [mem_filter] at hi; rw [mem_Ioc]; exact hi.2)
          _ = B := by rw [Nat.card_Ioc]; omega
      · rw [if_neg hk, zero_mul]
        apply le_of_eq
        apply sum_eq_zero
        intro i _
        rw [if_neg]
        intro h
        exact hk h.1
    have h1 := L34.card_major hH Imax f
    have hc : ((((range Imax ×ˢ range Imax).filter (fun p =>
        major p.1 (scell S p.1 f) ∧ p.1 < p.2 ∧ p.2 ≤ p.1 + B)).card : ℕ) : ℝ) ≤
        (((range Imax).filter (fun k => major k (scell S k f))).card : ℝ) * B := by
      exact_mod_cast hN
    calc _ ≤ _ := hc
      _ ≤ (K : ℝ) * B := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = 1 * K * B := by ring
  have key := Likelihood.ratio_exceptions_per_segment (range Imax ×ˢ range Imax) hH.nonneg
    (L34.sP S B) (fun p j => lR x y S θZ B c p.1 p.2 j)
    (fun p j f f' h => L34.lR_nest θZ B c p.1 p.2 j h)
    (fun p => gPS P S p.1) (fun _ => Nj) (fun p j _ f f' h => L34.lR_of_gPS hH θZ B c p.2 j h)
    B hB (fun p f => by
      obtain ⟨Tv, hT, hv⟩ := L34.sP_vals (S := S) B p f
      exact ⟨Tv, hT, fun f' h _ => hv f' (congrArg Prod.fst h)⟩)
    (fun p f => major p.1 (scell S p.1 f) ∧ p.1 < p.2 ∧ p.2 ≤ p.1 + B)
    (fun p f f' h => by
      have hS : Sn S p.1 f = Sn S p.1 f' := congrArg Prod.fst h
      simp only [L34.scell_of_Sn hH hS])
    zero_le_one (Nat.cast_nonneg K)
    (fun f => by convert hKc f using 3 <;> (ext p; simp only [Finset.mem_filter]))
  rw [L34.massJ_true hH, mul_one, mul_one] at key
  refine le_trans ?_ key
  unfold Likelihood.mass Likelihood.ex
  rw [Finset.sum_comm]
  refine sum_le_sum fun f _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hH.nonneg f)
  unfold Likelihood.ind
  refine L34.count_le _ _ _ _ (fun i => (kOf S major B i f, i)) (fun i hi h => ?_)
    (fun a _ b _ _ _ hab => (Prod.mk.inj hab).2)
  obtain ⟨ho, hR⟩ := h
  rw [mem_range] at hi
  have hk : kOf S major B i f ∈ Ico (i - B) i ∧ major (kOf S major B i f)
      (scell S (kOf S major B i f) f) := by
    unfold kOf
    rw [dif_pos (show ∃ k ∈ Ico (i - B) i, major k (scell S k f) from ho)]
    exact Nat.find_spec (show ∃ k ∈ Ico (i - B) i, major k (scell S k f) from ho)
  obtain ⟨hk1, hk2⟩ := hk
  rw [mem_Ico] at hk1
  have hle : i ≤ kOf S major B i f + B := by omega
  refine ⟨mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 hi⟩, ⟨hk2, hk1.2, hle⟩, ?_⟩
  dsimp only
  rw [L34.sP_eq hle]
  exact hR

end Prop3_1
end Halving
