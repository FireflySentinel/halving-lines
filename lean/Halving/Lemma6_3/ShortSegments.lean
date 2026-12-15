import Halving.Lemma6_3
import Halving.Thm2_2.Hyp
import Halving.LowerBound.LeavesAfterO

/-!
# Lemma 6.3, (6.8), with the short segments counted only after `𝒪` — `Thm2_2.H_eq6_8`

The versions of `Lemma6_3.eq6_8_seg`, `eq6_8_proc`,
`h_eq6_8_family`, `h_eq6_8_family'` (`Halving/Lemma6_3/SegModel.lean`, `Halving/Lemma6_3.lean`) in which the hypothesis
on the short segments only concerns the segments following a selected segment (Lemma 6.3,
`lem:heavyleaves`: "at most one such next segment on each path is short"), through
`LowerBound.eq6_8_O` (`Halving/LowerBound/LeavesAfterO.lean`):

* `eq6_8_seg_O`: on a segment model, `hshortO`: at most one `𝒪`-cell per path is followed by an
  angular step with `a_l < c_t K/3`;
* `eq6_8_proc_O`: on the process, `hshort`: at most one selected segment per path is followed by a
  segment with `a_{l+1} < c_t K/3` (an `𝒪`-segment is selected, `over_iff_heavy`);
* `h_eq6_8_family_O`, `h_eq6_8_family_O'`: averaged over the random choice;
* `h_eq6_8_holds : Thm2_2.H_eq6_8`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Lemma6_3

open Finset Process Packing LowerBound Rectangles

section Seg

variable {Ω : Type*} [Fintype Ω] {K A : Type*} [DecidableEq K] [DecidableEq A]
variable {M : SegModel Ω K A}
variable {q Cq Cv C8 : ℝ} (R : M.RData q Cq Cv C8)

/-- **(6.8) on a segment model, short segments counted only after `𝒪`** (as `eq6_8_seg`, through
`LowerBound.eq6_8_O`). -/
theorem eq6_8_seg_O (hq : 0 < q) (hCq : 1 ≤ Cq) (Lm : ℕ) (c3 c5 α c2 C Dmax ctK : ℝ)
    (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2) (hC : 0 ≤ C) (hDm0 : 0 ≤ Dmax)
    (hctK : 0 < ctK) (hthr : c2 * (C * Dmax / 2) < ctK / 6)
    (Dl : ℕ → Ω → ℝ) (hDmeas : MeasR M Dl) (hD0 : ∀ l ω, 0 ≤ Dl l ω) (hDmax : ∀ l ω, Dl l ω ≤ Dmax)
    (Oc good : ℕ → Ω → Prop) (hOmeas : MeasP M Oc) (hgmeas : MeasP M good) (eNG : ℝ)
    (hNG : ∑ ω, M.μ ω * ∑ l ∈ range Lm, (if Oc l ω ∧ ¬ good l ω then Dl l ω else 0) ≤ eNG)
    (hshortO : ∀ ω, ∑ l ∈ range Lm, (if Oc l ω ∧ M.al l ω < ctK / 3 then (1 : ℝ) else 0) ≤ 1)
    (hgood : ∀ l < Lm, ∀ ω, 0 < M.μ ω → good l ω →
      ∃ (Fs : Finset Ω) (Y : Ω → ℝ),
        DispHyp (fun ω' => if ω' ∈ hAt M l ω then M.μ ω' / M.toFilt.am (3 * l) ω else 0) Fs Y α
          (C * Dl l ω / 2))
    (hL5 : ∀ l < Lm, ∀ ω, 0 < M.μ ω → good l ω →
      (∑ ω' ∈ hAt M l ω with (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < M.toFilt.cond (3 * l) ω', M.μ ω')
        ≤ α / 4 * M.toFilt.am (3 * l) ω →
      (1 / q) * (∑ ω' ∈ hAt M l ω, M.μ ω' * M.tl l ω')
        + (c3 * (C * Dl l ω / 2) - c5) * M.toFilt.am (3 * l) ω
        ≤ ∑ ω' ∈ hAt M l ω, M.μ ω' * Real.logb 2 (R.rr (3 * l) ω' / R.rr (3 * l + 1) ω')) :
    (1 / q) * (∑ ω, M.μ ω * M.t Lm ω) - Lm * ((1 / q) * Real.logb 2 Cq + c5)
        + c3 * ((C / 2) * (∑ ω, M.μ ω * ∑ l ∈ range Lm, (if Oc l ω then Dl l ω else 0)
            - eNG - Dmax * ((4 / α) * (1 + (6 / ctK) *
              ∑ ω, M.μ ω * ∑ l ∈ range Lm, max (M.al l ω - M.tl l ω) 0))))
      ≤ ∑ ω, M.μ ω * ∑ l ∈ range Lm, Real.logb 2 (R.rr (3 * l) ω / R.rr (3 * l + 1) ω) := by
  have hp : ∀ ω, 0 ≤ M.μ ω := fun ω => M.nonneg ω
  have hp1 : ∑ ω, M.μ ω ≤ 1 := M.total.le
  set F := hAt M with hF
  set J := jAt M with hJ
  set Dl' := liftR Dl with hDl'
  set Oc' := liftP Oc with hOc'
  set good' := liftP good with hgood'
  have hD0' : ∀ l h, 0 ≤ Dl' l h := by
    intro l h; simp only [hDl', liftR]; split_ifs
    · exact hD0 _ _
    · exact le_rfl
  have hDmax' : ∀ l h, Dl' l h ≤ Dmax := by
    intro l h; simp only [hDl', liftR]; split_ifs
    · exact hDmax _ _
    · exact hDm0
  have hcellpt : ∀ l h, 0 < PH M.μ F l h → ∃ ω, 0 < M.μ ω ∧ F l ω = h := by
    intro l h hpos
    by_contra hcon
    push Not at hcon
    have : PH M.μ F l h ≤ 0 := by
      unfold PH
      refine sum_nonpos fun ω hω => ?_
      by_contra hn
      push Not at hn
      exact hcon ω hn (mem_filter.1 hω).2
    linarith
  have hNG' : ∑ l ∈ range Lm, ∑ h,
      (if Oc' l h ∧ ¬ good' l h then PH M.μ F l h * Dl' l h else 0) ≤ eNG := by
    have e : ∀ l, ∑ h, (if Oc' l h ∧ ¬ good' l h then PH M.μ F l h * Dl' l h else 0) =
        ∑ ω, M.μ ω * (if Oc l ω ∧ ¬ good l ω then Dl l ω else 0) := by
      intro l
      have := sum_PH_mul M l (fun h => if Oc' l h ∧ ¬ good' l h then Dl' l h else 0)
      rw [show (∑ h, (if Oc' l h ∧ ¬ good' l h then PH M.μ F l h * Dl' l h else 0)) =
          ∑ h, PH M.μ (hAt M) l h * (if Oc' l h ∧ ¬ good' l h then Dl' l h else 0) from
        sum_congr rfl fun h _ => by split_ifs <;> simp [hF], this]
      refine sum_congr rfl fun ω _ => ?_
      simp only [hOc', hgood', hDl', liftP_hAt hOmeas, liftP_hAt hgmeas, liftR_hAt hDmeas]
    rw [sum_congr rfl fun l _ => e l, sum_comm]
    refine le_trans (le_of_eq ?_) hNG
    exact sum_congr rfl fun ω _ => (mul_sum _ _ _).symm
  have hR : ∀ ω, ∑ l ∈ range Lm,
      (if Oc' l (F l ω) ∧ M.al l ω < ctK / 3 then (1 : ℝ) else 0) ≤ 1 := by
    intro ω
    refine le_trans (le_of_eq (sum_congr rfl fun l _ => ?_)) (hshortO ω)
    have e : Oc' l (F l ω) ↔ Oc l ω := liftP_hAt hOmeas l ω
    by_cases h1 : Oc l ω ∧ M.al l ω < ctK / 3
    · rw [if_pos ⟨e.2 h1.1, h1.2⟩, if_pos h1]
    · rw [if_neg (fun h => h1 ⟨e.1 h.1, h.2⟩), if_neg h1]
  have h10 : ∀ l < Lm, ∀ h, 0 < PH M.μ F l h → 0 < rI R l h ∧ (∀ j, 0 ≤ rJ R l h j) ∧
      (∀ j, 0 < cpr M.μ F J l h j → 0 < rJ R l h j) ∧
      ∑ j with 0 < cpr M.μ F J l h j, rJ R l h j ^ q ≤ Cq * rI R l h ^ q :=
    fun l _ h hpos => h_eq5_1_of_rdata R hq l h hpos
  have hcondP : ∀ l ω, condP M.μ F l (F l ω) =
      fun ω' => if ω' ∈ hAt M l ω then M.μ ω' / M.toFilt.am (3 * l) ω else 0 := by
    intro l ω
    funext ω'
    unfold condP
    rw [PH_hAt]
    have : (F l ω' = F l ω) ↔ ω' ∈ hAt M l ω := by
      rw [hF, hAt_eq_iff, mem_hAt]
    by_cases h : ω' ∈ hAt M l ω
    · rw [if_pos (this.2 h), if_pos h]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h]
  have hgood2 : ∀ l < Lm, ∀ h, 0 < PH M.μ F l h → good' l h →
      DispAt M.μ F α (fun l h => C * Dl' l h / 2) l h := by
    intro l hl h hpos hg
    obtain ⟨ω, hω, rfl⟩ := hcellpt l h hpos
    have hg' : good l ω := (liftP_hAt hgmeas l ω).1 hg
    obtain ⟨Fs, Y, hD⟩ := hgood l hl ω hω hg'
    refine ⟨Fs, Y, ?_⟩
    rw [hcondP]
    show DispHyp _ Fs Y α (C * Dl' l (F l ω) / 2)
    rw [show Dl' l (F l ω) = Dl l ω from liftR_hAt hDmeas l ω]
    exact hD
  have hcs : ∀ l ω (G : Finset Ω → ℝ),
      ∑ ω' ∈ hAt M l ω, M.μ ω' * G (jAt M l ω') =
        M.toFilt.am (3 * l) ω * ∑ j, cpr M.μ F J l (F l ω) j * G j := by
    intro l ω G
    rw [← PH_hAt, ← cell_sum F J hp l (F l ω) G]
    apply sum_congr _ (fun _ _ => rfl)
    ext ω'
    simp only [mem_filter, mem_univ, true_and, hF]
    rw [hAt_eq_iff, mem_hAt]
  have hL52 : ∀ l < Lm, ∀ h, 0 < PH M.μ F l h → good' l h →
      DispAt M.μ F α (fun l h => C * Dl' l h / 2) l h →
      ¬ Bc M.μ F J α c2 (fun l h => C * Dl' l h / 2) l h →
      (1 / q) * Ent M.μ F J l h + c3 * (C * Dl' l h / 2) - c5 ≤
        ∑ j, cpr M.μ F J l h j * cst (rI R) (rJ R) l h j := by
    intro l hl h hpos hg _ hB
    obtain ⟨ω, hω, rfl⟩ := hcellpt l h hpos
    have hg' : good l ω := (liftP_hAt hgmeas l ω).1 hg
    have hDw : Dl' l (F l ω) = Dl l ω := liftR_hAt hDmeas l ω
    rw [hDw]
    have hPpos : 0 < M.toFilt.am (3 * l) ω := by rw [← PH_hAt]; exact hpos
    have hFω : ∀ ω' ∈ hAt M l ω, F l ω = F l ω' := fun ω' hω' => by
      rw [hF, hAt_eq_iff]; exact ((mem_hAt M).1 hω').symm
    have h57 : (∑ ω' ∈ hAt M l ω with (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < M.toFilt.cond (3 * l) ω',
        M.μ ω') ≤ α / 4 * M.toFilt.am (3 * l) ω := by
      unfold Bc at hB
      push Not at hB
      simp only [hDw] at hB
      have e := hcs l ω (fun j =>
        if (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < cpr M.μ F J l (F l ω) j then (1 : ℝ) else 0)
      have e2 : ∑ j, cpr M.μ F J l (F l ω) j *
          (if (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < cpr M.μ F J l (F l ω) j then (1 : ℝ) else 0) =
          ∑ j with (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < cpr M.μ F J l (F l ω) j,
            cpr M.μ F J l (F l ω) j := by
        rw [sum_filter]; exact sum_congr rfl fun j _ => by split_ifs <;> simp
      have e3 : ∑ ω' ∈ hAt M l ω, M.μ ω' *
          (if (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < cpr M.μ F J l (F l ω) (jAt M l ω') then (1 : ℝ)
            else 0) =
          ∑ ω' ∈ hAt M l ω with (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < M.toFilt.cond (3 * l) ω',
            M.μ ω' := by
        rw [sum_filter]
        refine sum_congr rfl fun ω' hω' => ?_
        rw [hFω ω' hω', hJ, cpr_hAt]
        split_ifs <;> simp
      rw [← e3, e, e2]
      have := mul_le_mul_of_nonneg_left hB hPpos.le
      linarith
    have h5 := hL5 l hl ω hω hg' h57
    have eEnt : ∑ ω' ∈ hAt M l ω, M.μ ω' * M.tl l ω' =
        M.toFilt.am (3 * l) ω * Ent M.μ F J l (F l ω) := by
      have := hcs l ω (fun j => -Real.logb 2 (cpr M.μ F J l (F l ω) j))
      rw [Ent, ← this]
      refine sum_congr rfl fun ω' hω' => ?_
      rw [hFω ω' hω', hJ, cpr_hAt]; rfl
    have eCost : ∑ ω' ∈ hAt M l ω, M.μ ω' * Real.logb 2 (R.rr (3 * l) ω' / R.rr (3 * l + 1) ω') =
        M.toFilt.am (3 * l) ω * ∑ j, cpr M.μ F J l (F l ω) j * cst (rI R) (rJ R) l (F l ω) j := by
      rw [← hcs l ω (fun j => cst (rI R) (rJ R) l (F l ω) j)]
      refine sum_congr rfl fun ω' hω' => ?_
      rw [hFω ω' hω', hF, cst_hAt]
    rw [eEnt, eCost] at h5
    have : M.toFilt.am (3 * l) ω * ((1 / q) * Ent M.μ F J l (F l ω) + c3 * (C * Dl l ω / 2) - c5) ≤
        M.toFilt.am (3 * l) ω * ∑ j, cpr M.μ F J l (F l ω) j * cst (rI R) (rJ R) l (F l ω) j := by
      nlinarith
    exact le_of_mul_le_mul_left this hPpos
  have main := eq6_8_O F J (rI R) (rJ R) hp hp1 Lm q Cq c3 c5 α c2 C Dmax ctK hq hCq hc5 hc3 hα
    hc2 hC hDm0 hctK hthr Dl' hD0' hDmax' Oc' good' eNG hNG' (fun l ω => M.al l ω) hR h10 hgood2
    hL52
  rw [hF, hJ, Etot_eq, AngCost_eq] at main
  have eO : ∑ l ∈ range Lm, ∑ h, (if Oc' l h then PH M.μ (hAt M) l h * Dl' l h else 0) =
      ∑ ω, M.μ ω * ∑ l ∈ range Lm, (if Oc l ω then Dl l ω else 0) := by
    have e : ∀ l, ∑ h, (if Oc' l h then PH M.μ (hAt M) l h * Dl' l h else 0) =
        ∑ ω, M.μ ω * (if Oc l ω then Dl l ω else 0) := by
      intro l
      rw [show (∑ h, (if Oc' l h then PH M.μ (hAt M) l h * Dl' l h else 0)) =
          ∑ h, PH M.μ (hAt M) l h * (if Oc' l h then Dl' l h else 0) from
        sum_congr rfl fun h _ => by split_ifs <;> simp, sum_PH_mul M l]
      refine sum_congr rfl fun ω _ => ?_
      simp only [hOc', hDl', liftP_hAt hOmeas, liftR_hAt hDmeas]
    rw [sum_congr rfl fun l _ => e l, sum_comm]
    exact sum_congr rfl fun ω _ => (mul_sum _ _ _).symm
  have eT : ∑ ω, M.μ ω * ∑ l ∈ range Lm, max (M.al l ω - tinfo M.μ (hAt M) (jAt M) l ω) 0 =
      ∑ ω, M.μ ω * ∑ l ∈ range Lm, max (M.al l ω - M.tl l ω) 0 := by
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_congr rfl fun l _ => by rw [tinfo_eq]]
  rw [eO, eT] at main
  exact main

end Seg

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-- **(6.8) for one choice of the random data, short segments counted only after the selected
segments** (as `eq6_8_proc`). -/
theorem eq6_8_proc_O {π : Proc N Φ C} (hH : π.Hyp) {q Cq Cv C8 : ℝ} (R : π.model.RData q Cq Cv C8)
    (hR : R.rr = π.rr) (hq : 0 < q) (hCq : 1 ≤ Cq) (n : ℕ) (c2 c3 c5 α ctK : ℝ)
    (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2) (hC : 0 ≤ π.Cc) (hδ : 0 < π.δK)
    (hctK : 0 < ctK) (hthr : c2 * (π.Cc * π.δK / 2) < ctK / 6)
    (hL55 : HypL55 π q c2 c3 c5 α) (hDisp : HypDisp π hH α)
    (hshort : ∀ g, ∑ l ∈ range n, (if π.selected l g ∧ π.model.al (l + 1) g < ctK / 3
      then (1 : ℝ) else 0) ≤ 1)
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
  have hshortO : ∀ g, ∑ l ∈ range n,
      (if Oc π l g ∧ π.model.al l g < ctK / 3 then (1 : ℝ) else 0) ≤ 1 := by
    intro g
    set f : ℕ → ℝ := fun l => if Oc π l g ∧ π.model.al l g < ctK / 3 then (1 : ℝ) else 0 with hf
    have hf0 : ∀ l, 0 ≤ f l := fun l => by simp only [hf]; split_ifs <;> norm_num
    have hstep : ∀ l, f (l + 1) ≤
        (if π.selected l g ∧ π.model.al (l + 1) g < ctK / 3 then (1 : ℝ) else 0) := by
      intro l
      simp only [hf]
      by_cases h1 : Oc π (l + 1) g ∧ π.model.al (l + 1) g < ctK / 3
      · have hheavy := h1.1.2
        simp only [Nat.add_sub_cancel] at hheavy
        have hsel : π.selected l g := ((over_iff_heavy hH l g).2 hheavy).1
        rw [if_pos h1, if_pos ⟨hsel, h1.2⟩]
      · rw [if_neg h1]; split_ifs <;> norm_num
    calc ∑ l ∈ range n, f l ≤ ∑ l ∈ range (n + 1), f l :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ n)) fun l _ _ => hf0 l
      _ = ∑ l ∈ range n, f (l + 1) + f 0 := sum_range_succ' f n
      _ ≤ 1 := by
          have e0 : f 0 = 0 := by simp [hf, Oc]
          rw [e0, add_zero]
          exact (sum_le_sum fun l _ => hstep l).trans (hshort g)
  have main := eq6_8_seg_O R hq hCq n c3 c5 α c2 π.Cc π.δK ctK hc5 hc3 hα hc2 hC hδ.le hctK hthr
    (Dl π) (Dl_meas π) (fun l g => hDsc0 _ _) (fun l g => π.Dsc_le hδ _ _)
    (Oc π) (goodC π α) (Oc_meas π) (good_meas π α) (eNear + eSmall) hNG hshortO hgood hL5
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

variable {Θ : Type} [Fintype Θ] {w : Θ → ℝ}

/-- **(6.8) averaged over the random choice** (as `h_eq6_8_family`), with the hypothesis on the short
segments only after the selected segments. -/
theorem h_eq6_8_family_O (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {q Cq Cv C8 d L E52 a0 epsC43 ellMax s x : ℝ}
    (H : HypEq6_2 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr)
    (c2 c3 c5 α ctK : ℝ) (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2)
    (hctK : 0 < ctK) (hthr : c2 * (Pa.Cc * Pa.δK / 2) < ctK / 6)
    (hL55 : ∀ θ, HypL55 (π θ) q c2 c3 c5 α) (hDisp : ∀ θ, HypDisp (π θ) (H.hH θ) α)
    (hshort : ∀ θ g, ∑ l ∈ range n, (if (π θ).selected l g ∧ (π θ).model.al (l + 1) g < ctK / 3
      then (1 : ℝ) else 0) ≤ 1)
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
    have := eq6_8_proc_O (H.hH θ) (bumpR (R θ)) (by rw [bumpR_rr]; exact hR θ) H.hq (le_max_right _ _)
      n c2 c3 c5 α ctK hc5 hc3 hα hc2 (by rw [e1]; linarith [H.hC]) (by rw [e2]; exact H.hδ) hctK
      (by rw [e1, e2]; exact hthr) (hL55 θ) (hDisp θ) (hshort θ) (eNear θ) (eSmall θ) (hNear θ)
      (hSmall θ)
    rw [e1, e2] at this
    exact this
  have := avg_mono hw hθ
  rw [avg_sub, avg_add, avg_smul, avg_smul] at this
  linarith

/-- As `h_eq6_8_family'` (with (6.5)), short segments counted only after the selected segments. -/
theorem h_eq6_8_family_O' (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {q Cq Cv C8 d L E52 a0 epsC43 ellMax s x : ℝ}
    (H : HypEq6_2 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr)
    (c2 c3 c5 α ctK : ℝ) (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2)
    (hctK : 0 < ctK) (hthr : c2 * (Pa.Cc * Pa.δK / 2) < ctK / 6)
    (hL55 : ∀ θ, HypL55 (π θ) q c2 c3 c5 α) (hDisp : ∀ θ, HypDisp (π θ) (H.hH θ) α)
    (hshort : ∀ θ g, ∑ l ∈ range n, (if (π θ).selected l g ∧ (π θ).model.al (l + 1) g < ctK / 3
      then (1 : ℝ) else 0) ≤ 1)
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
  have h := h_eq6_8_family_O hw hw1 H R hR c2 c3 c5 α ctK hc5 hc3 hα hc2 hctK hthr hL55 hDisp hshort
    eNear eSmall hNear hSmall
  have hle : avg w (fun θ => err_eq6_8 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ) (eSmall θ)
      (Xpos (π θ) n)) ≤ avg w (fun θ => err_eq6_8 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ)
        (eSmall θ) (Ev (π θ) n + Ez (π θ) n + n / Real.log 2)) :=
    avg_mono hw fun θ => err_eq6_8_mono hc3 (by linarith [H.hC]) H.hδ.le hα hctK (Xpos_le (π θ) n)
  linarith


/-- **`Thm2_2.H_eq6_8`**: (6.8) (Lemma 6.3) for a family satisfying `Packing.HypEq6_2`, in the form of
`h_eq6_8_family'`, with the hypothesis on the short segments after the selected segments. -/
theorem h_eq6_8_holds : Thm2_2.H_eq6_8 := by
  intro N Φ _ C _ Θ _ w hw hw1 π Pa n q Cq Cv C8 d L E52 a0 epsC43 ellMax s x H R hR c2 c3 c5 α ctK
    hc5 hc3 hα hc2 hctK hthr hL55 hDisp hshort eNear eSmall hNear hSmall
  exact h_eq6_8_family_O' hw hw1 H R hR c2 c3 c5 α ctK hc5 hc3 hα hc2 hctK hthr hL55 hDisp hshort eNear
    eSmall hNear hSmall

end Lemma6_3
end Halving
