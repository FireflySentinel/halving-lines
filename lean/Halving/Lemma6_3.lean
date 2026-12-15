import Halving.Lemma6_3.Defs
import Halving.Packing
import Halving.Lemma6_3.Lemma5_5
import Halving.Lemma6_3.Dispersed
import Halving.Lemma6_3.OtherLeaves

/-!
# Lemma 6.3, (6.8), for the process of §6.1 — hypothesis `hEq6_8` of
`Packing.thm2_2_lower`

Lemma 6.3 (`lem:heavyleaves`, (6.8)): the expected sum of the changes of
the logarithmic local mass at the angular steps is at least
`(1/q) E t + c₁₀ C 𝒟 - e_{6.8}`, `c₁₀ = c₃/2`.

* `over_iff_heavy`: `𝒪` at segment `l+1` iff the record of the segment has the label of a leaf of
  information `> CD`; hence `𝒪`, the scale and the class are known to the history after segment `l+1`.
* `Oc`, `Dl`, `goodC`: on the history after `l` segments, the previous segment is `𝒪`, its scale, and
  "the hypothesis of Lemma 5.5 holds for the recorded centre with `u₀ = CD/2`" (all measurable for
  the history: `Oc_meas`, `Dl_meas`, `good_meas`).
* `eq6_8_proc`: (6.8) for one choice of the random data (`LowerBound.eq6_8` through `eq6_8_seg`).  The
  gain of the last `𝒪`-segment, whose next angular step is beyond `n`, costs at most `c₁₀ C δK`.
* `h_eq6_8_family`, `h_eq6_8_family'`: averaged over the random choice, in exactly the form of the
  hypothesis `hEq6_8` of `Packing.thm2_2_lower` (`c₁₀ = c₃/2`, `e_{6.8} = avg err_eq6_8`); in `h_eq6_8_family'` the
  term `E Σ (a_l - t_l)_+` is bounded by (6.5) (`Rectangles.SegModel.eq6_5_pos`).

Explicit hypotheses (per choice `θ`): `HypL55` (Lemma 5.5 on the history cells, from
`Marks.lemma5_5` and the auxiliary system of Lemma 5.1: `Halving/Lemma6_3/Lemma5_5.lean`), `HypDisp` (§6.4, the hypothesis of
Lemma 5.5 on far classes of probability `≥ 2^{-2D}`: `Halving/Lemma6_3/Dispersed.lean`), `hNear` and `hSmall`
(the `D`-weighted mass of the `𝒪`-leaves near a midline, resp. in classes of probability
`< 2^{-2D}`: `Halving/Lemma6_3/OtherLeaves.lean` and the random choices), `hshort` (§4.3: at most one segment per
path with `a_l < c_t K/3`, from the tree model), and `c₂ C δK / 2 < c_t K / 6`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Lemma6_3

open Finset Process Packing LowerBound Rectangles

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-! ### `𝒪` and the records -/

section One

variable {π : Proc N Φ C} (hH : π.Hyp)

/-- `𝒪` at segment `l+1` iff the record of the segment is that of a leaf of information `> CD`. -/
theorem over_iff_heavy (l : ℕ) (g : Φ) : Proc.Over hH l g ↔ heavyLab (π.recOf l g).lab := by
  constructor
  · intro ho
    rw [Proc.recOf_over hH l g ho]
    trivial
  · intro h
    by_cases hs : π.selected l g
    · rw [Proc.recOf_sel hH l g hs] at h
      unfold Proc.selRec at h
      split_ifs at h with hr hm
      · simp [heavyLab] at h
      · refine ⟨hs, hm, ?_⟩
        unfold Proc.Reg at hr
        push Not at hr
        exact hr hm
      · simp [heavyLab] at h
    · rw [π.recOf_unsel l g hs] at h
      simp [Proc.recUnsel, heavyLab] at h

variable (π)

theorem recOf_meas {l : ℕ} {g g' : Φ}
    (h : π.model.obs (3 * (l + 1)) g = π.model.obs (3 * (l + 1)) g') : π.recOf l g = π.recOf l g' :=
  (π.hist_succ_inj ((π.obs3_eq (l + 1) g g').1 h)).2.2

/-- The scale of the segment ending at history `l` (`l ≥ 1`). -/
def Dl (l : ℕ) (g : Φ) : ℝ := π.Dsc (l - 1) g

/-- The segment ending at history `l` is `𝒪`. -/
def Oc (l : ℕ) (g : Φ) : Prop := 1 ≤ l ∧ heavyLab (π.recOf (l - 1) g).lab

/-- The cell after `l` segments is `𝒪` and the hypothesis of Lemma 5.5 holds there for some point
`(x₀, y₀)` with `u₀ = CD/2`. -/
def goodC (α : ℝ) (l : ℕ) (g : Φ) : Prop :=
  Oc π l g ∧ ∃ (x0 y0 : ℝ) (Fs : Finset Φ),
    DispHyp (condH π l g) Fs (Yof π x0 y0) α (π.Cc * Dl π l g / 2)

theorem Dl_meas : MeasR π.model (Dl π) := by
  intro l ω ω' h
  have h' := π.model.toFilt.obs_le (show 3 * (l - 1) ≤ 3 * l by omega) h
  unfold Dl Proc.Dsc
  rw [(π.obs3_eq (l - 1) ω ω').1 h']

theorem Oc_meas : MeasP π.model (Oc π) := by
  intro l ω ω' h
  unfold Oc
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [recOf_meas π h]

theorem good_meas (α : ℝ) : MeasP π.model (goodC π α) := by
  intro l ω ω' h
  have e1 : condH π l ω = condH π l ω' := by
    unfold condH
    rw [(hAt_eq_iff π.model).2 h, π.model.toFilt.am_congr (3 * l) h]
  have e2 : Dl π l ω = Dl π l ω' := Dl_meas π l ω ω' h
  unfold goodC
  rw [e1, e2, Oc_meas π l ω ω' h]

end One

/-! ### (6.8) for one choice of the random data -/

/-- The error of (6.8): `n((1/q) log₂ C_q + c₅) + c₁₀ C (δK + e_near + e_small + δK (4/α)(1 + (6/(c_t K)) X))`,
`c₁₀ = c₃/2`, where `X` bounds `E Σ_l (a_l - t_l)_+`. -/
def err_eq6_8 (q Cq c3 c5 α ctK Cc δK : ℝ) (n : ℕ) (eNear eSmall X : ℝ) : ℝ :=
  n * ((1 / q) * Real.logb 2 Cq + c5)
    + c3 / 2 * Cc * (δK + eNear + eSmall + δK * ((4 / α) * (1 + (6 / ctK) * X)))

/-- `E Σ_{l<n} (a_l - t_l)_+`. -/
def Xpos (π : Proc N Φ C) (n : ℕ) : ℝ :=
  Ex π (fun g => ∑ l ∈ range n, max (π.model.al l g - π.model.tl l g) 0)

/-- The `𝒪`-sum on the histories and `𝒟`: only the last segment is lost. -/
theorem Dover_le_Osum {π : Proc N Φ C} (hH : π.Hyp) (hδ : 0 < π.δK) (n : ℕ) :
    Dover hH n ≤ ∑ g, π.μ g * ∑ l ∈ range n, (if Oc π l g then Dl π l g else 0) + π.δK := by
  have hpt : ∀ g, ∑ l ∈ range n, (if Proc.Over hH l g then π.Dsc l g else 0) ≤
      ∑ l ∈ range n, (if Oc π l g then Dl π l g else 0) + π.δK := by
    intro g
    rcases n with _ | m
    · simp; exact hδ.le
    · rw [sum_range_succ, sum_range_succ' (fun l => if Oc π l g then Dl π l g else 0)]
      have e0 : (if Oc π 0 g then Dl π 0 g else 0) = 0 := by simp [Oc]
      have e1 : ∀ l, (if Oc π (l + 1) g then Dl π (l + 1) g else 0) =
          (if Proc.Over hH l g then π.Dsc l g else 0) := by
        intro l
        have : Oc π (l + 1) g ↔ Proc.Over hH l g := by
          unfold Oc; simp only [Nat.add_sub_cancel]
          rw [over_iff_heavy hH]; simp
        by_cases ho : Proc.Over hH l g
        · rw [if_pos (this.2 ho), if_pos ho]; simp [Dl]
        · rw [if_neg (fun h => ho (this.1 h)), if_neg ho]
      rw [e0, add_zero, sum_congr rfl fun l _ => e1 l]
      have hlast : (if Proc.Over hH m g then π.Dsc m g else 0) ≤ π.δK := by
        split_ifs
        · exact π.Dsc_le hδ m g
        · exact hδ.le
      linarith
  unfold Dover Ex
  calc ∑ g, π.μ g * ∑ l ∈ range n, (if Proc.Over hH l g then π.Dsc l g else 0)
      ≤ ∑ g, π.μ g * (∑ l ∈ range n, (if Oc π l g then Dl π l g else 0) + π.δK) :=
        sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hpt g) (π.μ_pos g).le
    _ = ∑ g, π.μ g * ∑ l ∈ range n, (if Oc π l g then Dl π l g else 0) + π.δK := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, π.μ_sum, one_mul]

/-- **(6.8) for one choice of the random data** (Lemma 6.3): with `c₁₀ = c₃/2`,
  `(1/q) E t + c₁₀ C 𝒟 - err_eq6_8 ≤ E Σ_l log₂ (r(I_l,U_l)/r(I_{l+1},U_l))`. -/
theorem eq6_8_proc {π : Proc N Φ C} (hH : π.Hyp) {q Cq Cv C8 : ℝ} (R : π.model.RData q Cq Cv C8)
    (hR : R.rr = π.rr) (hq : 0 < q) (hCq : 1 ≤ Cq) (n : ℕ) (c2 c3 c5 α ctK : ℝ)
    (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2) (hC : 0 ≤ π.Cc) (hδ : 0 < π.δK)
    (hctK : 0 < ctK) (hthr : c2 * (π.Cc * π.δK / 2) < ctK / 6)
    (hL55 : HypL55 π q c2 c3 c5 α) (hDisp : HypDisp π hH α)
    (hshort : ∀ g, ∑ l ∈ range n, (if π.model.al l g < ctK / 3 then (1 : ℝ) else 0) ≤ 1)
    (eNear eSmall : ℝ)
    (hNear : ∑ g, π.μ g * ∑ l ∈ range n,
      (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0) ≤ eNear)
    (hSmall : ∑ g, π.μ g * ∑ l ∈ range n,
      (if Proc.Over hH l g ∧ classMass π l g < (2 : ℝ) ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0)
        ≤ eSmall) :
    (1 / q) * Et π n + (c3 / 2) * π.Cc * Dover hH n
        - err_eq6_8 q Cq c3 c5 α ctK π.Cc π.δK n eNear eSmall (Xpos π n)
      ≤ Ang π n := by
  have hDsc0 : ∀ l g, 0 ≤ π.Dsc l g := fun l g => π.Dsc_nonneg hδ.le l g
  -- the loss on the 𝒪-cells which are not good
  have hNG : ∑ g, π.model.μ g * ∑ l ∈ range n, (if Oc π l g ∧ ¬ goodC π α l g then Dl π l g else 0)
      ≤ eNear + eSmall := by
    have hpt : ∀ g, ∑ l ∈ range n, (if Oc π l g ∧ ¬ goodC π α l g then Dl π l g else 0) ≤
        ∑ l ∈ range n, (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0) +
        ∑ l ∈ range n, (if Proc.Over hH l g ∧ classMass π l g < (2 : ℝ) ^ (-(2 * π.Dsc l g))
          then π.Dsc l g else 0) := by
      intro g
      set f : ℕ → ℝ := fun l => if Oc π l g ∧ ¬ goodC π α l g then Dl π l g else 0 with hf
      have hf0 : ∀ l, 0 ≤ f l := fun l => by
        simp only [hf]; split_ifs
        · exact hDsc0 _ _
        · exact le_rfl
      have hstep : ∀ l, f (l + 1) ≤
          (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0) +
          (if Proc.Over hH l g ∧ classMass π l g < (2 : ℝ) ^ (-(2 * π.Dsc l g))
            then π.Dsc l g else 0) := by
        intro l
        have key : Oc π (l + 1) g ∧ ¬ goodC π α (l + 1) g →
            (Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab) ∨
            (Proc.Over hH l g ∧ classMass π l g < (2 : ℝ) ^ (-(2 * π.Dsc l g))) := by
          rintro ⟨⟨_, hheavy⟩, hng⟩
          simp only [Nat.add_sub_cancel] at hheavy
          have ho := (over_iff_heavy hH l g).2 hheavy
          by_contra hcon
          push Not at hcon
          obtain ⟨x0, y0, Fs, hD⟩ := hDisp l g (π.μ_pos g) ho (hcon.1 ho) (hcon.2 ho)
          have hDl : Dl π (l + 1) g = π.Dsc l g := by simp [Dl]
          refine hng ⟨⟨by omega, by simpa using hheavy⟩, x0, y0, Fs, ?_⟩
          rw [hDl]; exact hD
        simp only [hf]
        have hD := hDsc0 l g
        by_cases h1 : Oc π (l + 1) g ∧ ¬ goodC π α (l + 1) g
        · rw [if_pos h1]
          have hDl : Dl π (l + 1) g = π.Dsc l g := by simp [Dl]
          rw [hDl]
          rcases key h1 with h | h
          · rw [if_pos h]; split_ifs <;> linarith
          · rw [if_pos h]; split_ifs <;> linarith
        · rw [if_neg h1]; split_ifs <;> linarith
      calc ∑ l ∈ range n, f l ≤ ∑ l ∈ range (n + 1), f l :=
            sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ n)) fun l _ _ => hf0 l
        _ = ∑ l ∈ range n, f (l + 1) + f 0 := sum_range_succ' f n
        _ ≤ _ := by
          have e0 : f 0 = 0 := by simp [hf, Oc]
          rw [e0, add_zero, ← sum_add_distrib]
          exact sum_le_sum fun l _ => hstep l
    calc ∑ g, π.model.μ g * ∑ l ∈ range n, (if Oc π l g ∧ ¬ goodC π α l g then Dl π l g else 0)
        ≤ ∑ g, π.μ g * (∑ l ∈ range n,
            (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0) +
          ∑ l ∈ range n, (if Proc.Over hH l g ∧ classMass π l g < (2 : ℝ) ^ (-(2 * π.Dsc l g))
            then π.Dsc l g else 0)) :=
          sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hpt g) (π.μ_pos g).le
      _ ≤ eNear + eSmall := by
          simp only [mul_add, sum_add_distrib]
          linarith
  have hgood : ∀ l < n, ∀ ω, 0 < π.model.μ ω → goodC π α l ω →
      ∃ (Fs : Finset Φ) (Y : Φ → ℝ),
        DispHyp (fun ω' => if ω' ∈ hAt π.model l ω then π.model.μ ω' / π.model.toFilt.am (3 * l) ω else 0) Fs Y α
          (π.Cc * Dl π l ω / 2) := by
    intro l _ ω _ hg
    obtain ⟨_, x0, y0, Fs, hD⟩ := hg
    exact ⟨Fs, Yof π x0 y0, hD⟩
  have hL5 : ∀ l < n, ∀ ω, 0 < π.model.μ ω → goodC π α l ω →
      (∑ ω' ∈ hAt π.model l ω with (2 : ℝ) ^ (-(c2 * (π.Cc * Dl π l ω / 2))) < π.model.toFilt.cond (3 * l) ω',
          π.model.μ ω') ≤ α / 4 * π.model.toFilt.am (3 * l) ω →
      (1 / q) * (∑ ω' ∈ hAt π.model l ω, π.model.μ ω' * π.model.tl l ω')
        + (c3 * (π.Cc * Dl π l ω / 2) - c5) * π.model.toFilt.am (3 * l) ω
        ≤ ∑ ω' ∈ hAt π.model l ω, π.model.μ ω' * Real.logb 2 (R.rr (3 * l) ω' / R.rr (3 * l + 1) ω') := by
    intro l _ ω hω hg h57
    obtain ⟨_, x0, y0, Fs, hD⟩ := hg
    rw [hR]
    have hu : 0 ≤ π.Cc * Dl π l ω / 2 := by
      have := hDsc0 (l - 1) ω
      unfold Dl; positivity
    exact hL55 l ω _ hu hω x0 y0 Fs hD h57
  have main := eq6_8_seg R hq hCq n c3 c5 α c2 π.Cc π.δK ctK hc5 hc3 hα hc2 hC hδ.le hctK hthr
    (Dl π) (Dl_meas π) (fun l g => hDsc0 _ _) (fun l g => π.Dsc_le hδ _ _)
    (Oc π) (goodC π α) (Oc_meas π) (good_meas π α) (eNear + eSmall) hNG hshort hgood hL5
  rw [hR] at main
  have hO := Dover_le_Osum hH hδ n
  have eOs : (∑ g, π.μ g * ∑ l ∈ range n, (if Oc π l g then Dl π l g else 0)) =
      ∑ ω, π.model.μ ω * ∑ l ∈ range n, (if Oc π l ω then Dl π l ω else 0) := rfl
  rw [eOs] at hO
  have hk : 0 ≤ c3 * (π.Cc / 2) := by positivity
  have hO' := mul_le_mul_of_nonneg_left hO hk
  have eEt : Et π n = ∑ ω, π.model.μ ω * π.model.t n ω := rfl
  have eAng : Ang π n = ∑ ω, π.model.μ ω * ∑ l ∈ range n,
      Real.logb 2 (π.rr (3 * l) ω / π.rr (3 * l + 1) ω) := rfl
  have eX : Xpos π n = ∑ ω, π.model.μ ω * ∑ l ∈ range n, max (π.model.al l ω - π.model.tl l ω) 0 :=
    rfl
  rw [eEt, eAng]
  unfold err_eq6_8
  rw [eX]
  set Os := ∑ ω, π.model.μ ω * ∑ l ∈ range n, (if Oc π l ω then Dl π l ω else 0) with hOs
  set X := ∑ ω, π.model.μ ω * ∑ l ∈ range n, max (π.model.al l ω - π.model.tl l ω) 0 with hX
  set Z := π.δK * (4 / α * (1 + 6 / ctK * X)) with hZ
  have e1 : c3 * (π.Cc / 2 * (Os - (eNear + eSmall) - Z)) =
      c3 * (π.Cc / 2) * Os - c3 / 2 * π.Cc * (eNear + eSmall + Z) := by ring
  have e2 : c3 * (π.Cc / 2) * Dover hH n = c3 / 2 * π.Cc * Dover hH n := by ring
  have e3 : c3 * (π.Cc / 2) * (Os + π.δK) = c3 * (π.Cc / 2) * Os + c3 / 2 * π.Cc * π.δK := by ring
  have e4 : c3 / 2 * π.Cc * (π.δK + eNear + eSmall + Z) =
      c3 / 2 * π.Cc * π.δK + c3 / 2 * π.Cc * (eNear + eSmall + Z) := by ring
  rw [e1] at main
  rw [e2, e3] at hO'
  rw [e4]
  linarith

/-! ### Averaged over the random choice -/

/-- `RData` with the constant of (5.1) raised to `max C_q 1`. -/
def bumpR {Ω : Type*} [Fintype Ω] {K A : Type*} [DecidableEq K] [DecidableEq A]
    {M : SegModel Ω K A} {q Cq Cv C8 : ℝ} (R : M.RData q Cq Cv C8) :
    M.RData q (max Cq 1) Cv C8 :=
  { R with
    ang_eq5_1 := fun l ω S hS hinj =>
      (R.ang_eq5_1 l ω S hS hinj).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (R.pos _ _).le _)) }

theorem bumpR_rr {Ω : Type*} [Fintype Ω] {K A : Type*} [DecidableEq K] [DecidableEq A]
    {M : SegModel Ω K A} {q Cq Cv C8 : ℝ} (R : M.RData q Cq Cv C8) : (bumpR R).rr = R.rr := rfl

variable {Θ : Type} [Fintype Θ] {w : Θ → ℝ}

/-- **(6.8) averaged over the random choice, in the form of the hypothesis `hEq6_8` of
`Packing.thm2_2_lower`**, with `c₁₀ = c₃/2` and `e_{6.8} = avg w (err_eq6_8 …)` (constant of (5.1) taken as
`max C_q 1`). -/
theorem h_eq6_8_family (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {q Cq Cv C8 d L E52 a0 epsC43 ellMax s x : ℝ}
    (H : HypEq6_2 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr)
    (c2 c3 c5 α ctK : ℝ) (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2)
    (hctK : 0 < ctK) (hthr : c2 * (Pa.Cc * Pa.δK / 2) < ctK / 6)
    (hL55 : ∀ θ, HypL55 (π θ) q c2 c3 c5 α) (hDisp : ∀ θ, HypDisp (π θ) (H.hH θ) α)
    (hshort : ∀ θ g, ∑ l ∈ range n, (if (π θ).model.al l g < ctK / 3 then (1 : ℝ) else 0) ≤ 1)
    (eNear eSmall : Θ → ℝ)
    (hNear : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ ¬ farLab ((π θ).recOf l g).lab then (π θ).Dsc l g else 0)
        ≤ eNear θ)
    (hSmall : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ classMass (π θ) l g < (2 : ℝ) ^ (-(2 * (π θ).Dsc l g))
        then (π θ).Dsc l g else 0) ≤ eSmall θ) :
    (1 / q) * avg w (fun θ => Et (π θ) n) + (c3 / 2) * Pa.Cc * avg w (fun θ => Dover (H.hH θ) n)
        - avg w (fun θ => err_eq6_8 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ) (eSmall θ)
            (Xpos (π θ) n))
      ≤ avg w (fun θ => Ang (π θ) n) := by
  have hθ : ∀ θ, (1 / q) * Et (π θ) n + (c3 / 2) * Pa.Cc * Dover (H.hH θ) n
      - err_eq6_8 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ) (eSmall θ) (Xpos (π θ) n)
      ≤ Ang (π θ) n := by
    intro θ
    have e1 : (π θ).Cc = Pa.Cc := congrArg Params.Cc (H.hPa θ)
    have e2 : (π θ).δK = Pa.δK := congrArg Params.δK (H.hPa θ)
    have := eq6_8_proc (H.hH θ) (bumpR (R θ)) (by rw [bumpR_rr]; exact hR θ) H.hq (le_max_right _ _)
      n c2 c3 c5 α ctK hc5 hc3 hα hc2 (by rw [e1]; linarith [H.hC]) (by rw [e2]; exact H.hδ) hctK
      (by rw [e1, e2]; exact hthr) (hL55 θ) (hDisp θ) (hshort θ) (eNear θ) (eSmall θ) (hNear θ)
      (hSmall θ)
    rw [e1, e2] at this
    exact this
  have := avg_mono hw hθ
  rw [avg_sub, avg_add, avg_smul, avg_smul] at this
  linarith

/-- (6.5) bounds `E Σ_l (a_l - t_l)_+` by `E(v + z) + n / ln 2` (`Rectangles.SegModel.eq6_5_pos`). -/
theorem Xpos_le (π : Proc N Φ C) (n : ℕ) : Xpos π n ≤ Ev π n + Ez π n + n / Real.log 2 := by
  have := π.model.eq6_5_pos n (fun g => π.μ_pos g)
  unfold Xpos Ev Ez Ex
  rw [← sum_add_distrib]
  simp only [← mul_add]
  exact this

theorem err_eq6_8_mono {q Cq c3 c5 α ctK Cc δK : ℝ} {n : ℕ} {eNear eSmall X X' : ℝ} (hc3 : 0 ≤ c3)
    (hC : 0 ≤ Cc) (hδ : 0 ≤ δK) (hα : 0 < α) (hctK : 0 < ctK) (hX : X ≤ X') :
    err_eq6_8 q Cq c3 c5 α ctK Cc δK n eNear eSmall X ≤ err_eq6_8 q Cq c3 c5 α ctK Cc δK n eNear eSmall X' := by
  unfold err_eq6_8
  have h1 : (6 / ctK) * X ≤ (6 / ctK) * X' := mul_le_mul_of_nonneg_left hX (by positivity)
  have h2 : (4 / α) * (1 + (6 / ctK) * X) ≤ (4 / α) * (1 + (6 / ctK) * X') :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : δK * ((4 / α) * (1 + (6 / ctK) * X)) ≤ δK * ((4 / α) * (1 + (6 / ctK) * X')) :=
    mul_le_mul_of_nonneg_left h2 hδ
  have h4 : 0 ≤ c3 / 2 * Cc := by positivity
  nlinarith

/-- **(6.8) averaged, with (6.5)**: as `h_eq6_8_family`, with `X = E(v + z) + n / ln 2`. -/
theorem h_eq6_8_family' (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {q Cq Cv C8 d L E52 a0 epsC43 ellMax s x : ℝ}
    (H : HypEq6_2 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr)
    (c2 c3 c5 α ctK : ℝ) (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2)
    (hctK : 0 < ctK) (hthr : c2 * (Pa.Cc * Pa.δK / 2) < ctK / 6)
    (hL55 : ∀ θ, HypL55 (π θ) q c2 c3 c5 α) (hDisp : ∀ θ, HypDisp (π θ) (H.hH θ) α)
    (hshort : ∀ θ g, ∑ l ∈ range n, (if (π θ).model.al l g < ctK / 3 then (1 : ℝ) else 0) ≤ 1)
    (eNear eSmall : Θ → ℝ)
    (hNear : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ ¬ farLab ((π θ).recOf l g).lab then (π θ).Dsc l g else 0)
        ≤ eNear θ)
    (hSmall : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ classMass (π θ) l g < (2 : ℝ) ^ (-(2 * (π θ).Dsc l g))
        then (π θ).Dsc l g else 0) ≤ eSmall θ) :
    (1 / q) * avg w (fun θ => Et (π θ) n) + (c3 / 2) * Pa.Cc * avg w (fun θ => Dover (H.hH θ) n)
        - avg w (fun θ => err_eq6_8 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ) (eSmall θ)
            (Ev (π θ) n + Ez (π θ) n + n / Real.log 2))
      ≤ avg w (fun θ => Ang (π θ) n) := by
  have h := h_eq6_8_family hw hw1 H R hR c2 c3 c5 α ctK hc5 hc3 hα hc2 hctK hthr hL55 hDisp hshort
    eNear eSmall hNear hSmall
  have hle : avg w (fun θ => err_eq6_8 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ) (eSmall θ)
      (Xpos (π θ) n)) ≤ avg w (fun θ => err_eq6_8 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ)
        (eSmall θ) (Ev (π θ) n + Ez (π θ) n + n / Real.log 2)) :=
    avg_mono hw fun θ => err_eq6_8_mono hc3 (by linarith [H.hC]) H.hδ.le hα hctK (Xpos_le (π θ) n)
  linarith


/-- **Theorem 2.2 (lower bound `ℋ ≥ β g₀ W_*/2`) with `hEq6_8` supplied by (6.8)** (`h_eq6_8_family'`):
`Packing.thm2_2_lower` with `c₁₀ = c₃/2` and `e_{6.8}` the averaged error of `err_eq6_8`. -/
theorem thm2_2_lower_h_eq6_8 (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {q Cq Cv C8 d L E52 a0 epsC43 ellMax s x : ℝ}
    (H : HypEq6_2 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr)
    (c2 c3 c5 α ctK : ℝ) (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2)
    (hctK : 0 < ctK) (hthr : c2 * (Pa.Cc * Pa.δK / 2) < ctK / 6)
    (hL55 : ∀ θ, HypL55 (π θ) q c2 c3 c5 α) (hDisp : ∀ θ, HypDisp (π θ) (H.hH θ) α)
    (hshort : ∀ θ g, ∑ l ∈ range n, (if (π θ).model.al l g < ctK / 3 then (1 : ℝ) else 0) ≤ 1)
    (eNear eSmall : Θ → ℝ)
    (hNear : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ ¬ farLab ((π θ).recOf l g).lab then (π θ).Dsc l g else 0)
        ≤ eNear θ)
    (hSmall : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ classMass (π θ) l g < (2 : ℝ) ^ (-(2 * (π θ).Dsc l g))
        then (π θ).Dsc l g else 0) ≤ eSmall θ)
    (g0 W eL53 η1 η2 : ℝ)
    (hL53 : avg w (fun θ => Msum (H.hH θ) n) - avg w (fun θ => Hsum (H.hH θ) n) - eL53 ≤
      avg w (fun θ => Space (π θ) n))
    (hsel : g0 * W ≤ avg w (fun θ => Dsel (π θ) n))
    (hpt : ∀ θ p, (∑ g' ∈ univ.filter (fun g' => (π θ).P g' = p), (π θ).μ g') *
      2 ^ ((1 - (1 - a0) / 2) * L) ≤ 2 ^ (-Pa.δK))
    (hCbig : 1 ≤ c3 / 2 * Pa.Cc - d)
    (hq' : (d - 1 / q) * (a0 * L + epsC43) ≤ η1 * W)
    (herr : err_eq6_2 d E52 ellMax s x epsC43 + d * err_eq6_1 Pa.b0 n + eL53 +
      avg w (fun θ => err_eq6_8 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ) (eSmall θ)
        (Ev (π θ) n + Ez (π θ) n + n / Real.log 2)) + n * Real.logb 2 Cv ≤ η2 * W)
    (hsmall : (1 - d) * (Pa.δK * (n * (4 * (2 : ℝ) ^ (-s) + epsC43 / x))) + (η1 + η2) * W ≤
      (1 - d) * g0 / 2 * W) :
    (1 - d) * g0 / 2 * W ≤ avg w (fun θ => Hsum (H.hH θ) n) :=
  thm2_2_lower hw hw1 H R hR (c3 / 2) g0 W eL53 _ η1 η2 hL53
    (h_eq6_8_family' hw hw1 H R hR c2 c3 c5 α ctK hc5 hc3 hα hc2 hctK hthr hL55 hDisp hshort
      eNear eSmall hNear hSmall) hsel hpt hCbig hq' herr hsmall


/-! ### (6.8) on the concrete model with the hypotheses discharged -/

/-- **(6.8) (Lemma 6.3) on the concrete model, in the form of the hypothesis `hEq6_8` of
`Packing.thm2_2_lower`**, under `dExp < 1`, for processes built on a `Flags.FlagSetup` `F`:
`c₁₀ = c₃/2` and `e_{6.8} = avg err_eq6_8 …` with `e_near = K_b/(C-1) · E Σ_sel D`, `e_small = 2n`,
`X = E(v+z) + n/ln 2`.  Constants: `c₂` (from `p = 1/dExp`), `c₃` (from `p, α`), `c₅` (from `p, α, q`),
`D₀` (from `A, κ, γ, C`).
Lemma 5.5 on the history cells: `hypL55_dExp` (`Halving/Lemma6_3/Lemma5_5.lean`); the hypothesis of Lemma 5.5 on
`𝒪`: `hypDisp_of_scale` (`Halving/Lemma6_3/Dispersed.lean`); the excluded labels: `near_midline_le`,
`small_classes_le` (`Halving/Lemma6_3/OtherLeaves.lean`).
Explicit hypotheses (proved elsewhere): the good positions after the selected segments
(`HypGoodPos`, from the tree model through `TreeInput`), the flags of the process are flags of `F`
with the coordinates and local mass of `F` (`TreeInput`), all scales `≥ D₀` (parameter choice, `K` large),
`c₂ C δK/2 < c_t K/6` (parameter choice), at most one segment per path with `a_l < c_t K/3`
(`hshort`, §4.3, from the tree model), and the bound `hB` of the (2.6) quantity on the near-midline levels by
`K_b · E Σ_sel D` (the random choices: the shift chosen in every segment, Lemma 2.6). -/
theorem h_eq6_8_concrete (hd : dExp < 1) :
    ∃ c2 : ℝ, 0 < c2 ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ c3 : ℝ, 0 < c3 ∧
    ∀ q : ℝ, 1 / dExp < q → q ≤ 1 / dExp + 1 → ∃ c5 : ℝ, 0 ≤ c5 ∧
    ∀ A κ γ Cc : ℝ, 0 < γ → 0 < κ → 4 < Cc → ∃ D0 : ℝ,
    ∀ {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] {Θ : Type} [Fintype Θ]
      (w : Θ → ℝ), (∀ θ, 0 ≤ w θ) → ∑ θ, w θ = 1 →
      ∀ {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {Cq Cv C8 d L E52 a0 epsC43 ellMax s x : ℝ}
        (H : HypEq6_2 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
        (R : ∀ θ, (π θ).model.RData q Cq Cv C8), (∀ θ, (R θ).rr = (π θ).rr) →
      ∀ (F : Flags.FlagSetup N), (∀ θ, (π θ).x = F.x) → (∀ θ, (π θ).y = F.y) →
        (∀ θ, (π θ).r = F.r) →
        (∀ θ g, ∃ f ∈ F.flags, (π θ).P g = f.2 ∧ (π θ).S g = F.flagSlope f) →
      Pa.A = A → Pa.κ = κ → Pa.Cc = Cc →
      (∀ θ, HypGoodPos (π θ).toInput α γ) →
      (∀ θ l g, D0 ≤ (π θ).Dsc l g) →
      ∀ ctK : ℝ, 0 < ctK → c2 * (Cc * Pa.δK / 2) < ctK / 6 →
      (∀ θ g, ∑ l ∈ range n, (if (π θ).model.al l g < ctK / 3 then (1 : ℝ) else 0) ≤ 1) →
      ∀ Kb : ℝ, (∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
          (if (π θ).selected l g then bMid (H.hH θ) l g else 0) ≤ Kb * Dsel (π θ) n) →
      (1 / q) * avg w (fun θ => Et (π θ) n) + (c3 / 2) * Pa.Cc * avg w (fun θ => Dover (H.hH θ) n)
          - avg w (fun θ => err_eq6_8 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n
              (Kb / (Pa.Cc - 1) * Dsel (π θ) n) (2 * n) (Ev (π θ) n + Ez (π θ) n + n / Real.log 2))
        ≤ avg w (fun θ => Ang (π θ) n) := by
  obtain ⟨c2, hc2, hα⟩ := hypL55_dExp hd
  refine ⟨c2, hc2, fun α hα0 hα1 => ?_⟩
  obtain ⟨c3, hc3, hq⟩ := hα α hα0 hα1
  refine ⟨c3, hc3, fun q hq0 hq1 => ?_⟩
  obtain ⟨c5, hc5, hL⟩ := hq q hq0 hq1
  refine ⟨c5, hc5, fun A κ γ Cc hγ hκ hC => ?_⟩
  obtain ⟨D0, hD0⟩ := hypDisp_of_scale (A := A) (κ := κ) (γ := γ) (Cc := Cc) hγ hκ hC
  refine ⟨D0, ?_⟩
  intro N Φ _ C _ Θ _ w hw hw1 π Pa n Cq Cv C8 d L E52 a0 epsC43 ellMax s x H R hR F hxF hyF hrF
    hflag hA hκ' hC' hGP hDs ctK hctK hthr hshort Kb hB
  have eA : ∀ θ, (π θ).A = Pa.A := fun θ => congrArg Params.A (H.hPa θ)
  have eκ : ∀ θ, (π θ).κ = Pa.κ := fun θ => congrArg Params.κ (H.hPa θ)
  have eC : ∀ θ, (π θ).Cc = Pa.Cc := fun θ => congrArg Params.Cc (H.hPa θ)
  have eδ : ∀ θ, (π θ).δK = Pa.δK := fun θ => congrArg Params.δK (H.hPa θ)
  have hL55 : ∀ θ, HypL55 (π θ) q c2 c3 c5 α := fun θ =>
    hL (π θ) F (H.hH θ) (hxF θ) (hyF θ) (hrF θ) (hflag θ)
  have hDisp : ∀ θ, HypDisp (π θ) (H.hH θ) α := fun θ =>
    hD0 (π θ) (H.hH θ) α (by rw [eA θ, hA]) (by rw [eκ θ, hκ']) (by rw [eC θ, hC']) (hGP θ) (hDs θ)
  have hNear : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ ¬ farLab ((π θ).recOf l g).lab then (π θ).Dsc l g else 0)
        ≤ Kb / (Pa.Cc - 1) * Dsel (π θ) n := by
    intro θ
    have h1 : 1 < (π θ).Cc := by rw [eC θ, hC']; linarith
    have := near_midline_le (H.hH θ) (by rw [eδ θ]; exact H.hδ.le) h1 n Kb (hB θ)
    rwa [eC θ] at this
  have hSmall : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ classMass (π θ) l g < (2 : ℝ) ^ (-(2 * (π θ).Dsc l g))
        then (π θ).Dsc l g else 0) ≤ 2 * n := fun θ =>
    small_classes_le (H.hH θ) (by rw [eδ θ]; exact H.hδ.le) n
  exact h_eq6_8_family' hw hw1 H R hR c2 c3 c5 α ctK hc5 hc3.le hα0 hc2.le hctK
    (by rw [hC']; exact hthr) hL55 hDisp hshort (fun θ => Kb / (Pa.Cc - 1) * Dsel (π θ) n)
    (fun _ => 2 * (n : ℝ)) hNear hSmall

end Lemma6_3
end Halving
