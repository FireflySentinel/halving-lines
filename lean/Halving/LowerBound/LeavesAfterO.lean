import Halving.LowerBound.Leaves

/-!
# §6.4: (6.8) with the short segments counted only after `𝒪`

Versions of `eq6_8_B`, `eq6_8_D`, `eq6_8` (`Halving/LowerBound/Leaves.lean`) in which the
hypothesis on the short segments is only required for the angular steps that follow an
`𝒪`-cell: Lemma 6.3 (`lem:heavyleaves`) uses the events `𝓑_l` only on `𝒪`, and "at most one such
next segment on each path is short" concerns only the segments following a selected segment.

* `eq6_8_B_O`: `Σ_l Pr(𝒪 ∧ 𝓑_l) ≤ (4/α)(1 + (6/(c_t K)) E Σ_l (a_{l+1} - t_{l+1})_+)`, under
  "on every path at most one `𝒪`-cell is followed by `a < c_t K/3`".
* `eq6_8_D_O`: the bookkeeping of `D` with `𝓑_l` counted on `𝒪` only.
* `eq6_8_O`: (6.8) in the finite model with this hypothesis.

Numbering: equation, lemma and section numbers are those of the paper (`halving_lines.tex`).
-/

namespace Halving.LowerBound

open Finset Real

section StepsO

variable {Ω Hc Jc : Type*} [Fintype Ω] [Fintype Hc] [DecidableEq Hc] [Fintype Jc]
  [DecidableEq Jc]
variable {p : Ω → ℝ} (F : ℕ → Ω → Hc) (J : ℕ → Ω → Jc)
variable (rI : ℕ → Hc → ℝ) (rJ : ℕ → Hc → Jc → ℝ)

open Classical in
/-- (6.8), the bound on the events `𝓑_l` (as `eq6_8_B`), counted only on the cells `Ob` (the
`𝒪`-cells): if on every path at most one `Ob`-cell is followed by an angular step with original
information `a < c_t K/3`, then
  `Σ_l Pr(Ob ∧ 𝓑_l) ≤ (4/α)(1 + (6/(c_t K)) E Σ_l (a_{l+1} - t_{l+1})_+)`. -/
theorem eq6_8_B_O (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω ≤ 1) (Lm : ℕ) (α c2 ctK : ℝ) (hα : 0 < α)
    (hctK : 0 < ctK) (u0 : ℕ → Hc → ℝ) (a : ℕ → Ω → ℝ) (Ob : ℕ → Hc → Prop)
    (hR : ∀ ω, ∑ l ∈ range Lm, (if Ob l (F l ω) ∧ a l ω < ctK / 3 then (1 : ℝ) else 0) ≤ 1)
    (hthr : ∀ l h, c2 * u0 l h < ctK / 6) :
    ∑ l ∈ range Lm, ∑ h, (if Ob l h ∧ Bc p F J α c2 u0 l h then PH p F l h else 0)
      ≤ (4 / α) * (1 + (6 / ctK) *
          ∑ ω, p ω * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0) := by
  let Tl : ℕ → Ω → Prop := fun l ω =>
    (2 : ℝ) ^ (-(c2 * u0 l (F l ω))) < cpr p F J l (F l ω) (J l ω)
  have hpoint : ∀ l ω, Ob l (F l ω) → Tl l ω →
      1 ≤ (if Ob l (F l ω) ∧ a l ω < ctK / 3 then (1 : ℝ) else 0)
        + (6 / ctK) * max (a l ω - tinfo p F J l ω) 0 := by
    intro l ω hO hT
    have hcp : 0 < cpr p F J l (F l ω) (J l ω) := lt_trans (by positivity) hT
    have ht : tinfo p F J l ω < c2 * u0 l (F l ω) := by
      unfold tinfo
      have := logb_lt_logb (b := 2) (by norm_num) (by positivity) hT
      rw [logb_rpow (by norm_num) (by norm_num)] at this
      linarith
    by_cases hRl : a l ω < ctK / 3
    · rw [if_pos ⟨hO, hRl⟩]
      have : 0 ≤ (6 / ctK) * max (a l ω - tinfo p F J l ω) 0 := by positivity
      linarith
    · rw [if_neg (fun h => hRl h.2), zero_add]
      have h1 : ctK / 3 ≤ a l ω := not_lt.1 hRl
      have h2 := hthr l (F l ω)
      have hm : ctK / 6 ≤ max (a l ω - tinfo p F J l ω) 0 :=
        le_trans (by linarith) (le_max_left _ _)
      calc (1 : ℝ) = (6 / ctK) * (ctK / 6) := by field_simp
        _ ≤ (6 / ctK) * max (a l ω - tinfo p F J l ω) 0 :=
          mul_le_mul_of_nonneg_left hm (by positivity)
  have hseg : ∀ l, (α / 4) * ∑ h, (if Ob l h ∧ Bc p F J α c2 u0 l h then PH p F l h else 0) ≤
      ∑ ω, p ω * (if Ob l (F l ω) ∧ Bc p F J α c2 u0 l (F l ω) ∧ Tl l ω then (1 : ℝ) else 0) := by
    intro l
    have hreg := sum_cells F J hp l (fun h j =>
      if Ob l h ∧ Bc p F J α c2 u0 l h ∧ (2 : ℝ) ^ (-(c2 * u0 l h)) < cpr p F J l h j
      then (1 : ℝ) else 0)
    simp only [Tl]
    rw [hreg, mul_sum]
    apply sum_le_sum
    intro h _
    by_cases hO : Ob l h
    · by_cases hB : Bc p F J α c2 u0 l h
      · simp only [hO, hB, true_and, ite_true]
        have hB' := hB
        unfold Bc at hB'
        rw [sum_filter] at hB'
        have hPH := PH_nonneg F hp l h
        have e : ∑ j, cpr p F J l h j *
            (if (2 : ℝ) ^ (-(c2 * u0 l h)) < cpr p F J l h j then (1 : ℝ) else 0) =
            ∑ j, (if (2 : ℝ) ^ (-(c2 * u0 l h)) < cpr p F J l h j then cpr p F J l h j else 0) :=
          sum_congr rfl fun j _ => by split_ifs <;> simp
        rw [e, mul_comm]
        exact mul_le_mul_of_nonneg_left hB'.le hPH
      · simp [hO, hB]
    · simp [hO]
  have hsumseg := sum_le_sum fun l (_ : l ∈ range Lm) => hseg l
  rw [← mul_sum] at hsumseg
  have hdom : ∀ ω, ∑ l ∈ range Lm, p ω *
      (if Ob l (F l ω) ∧ Bc p F J α c2 u0 l (F l ω) ∧ Tl l ω then (1 : ℝ) else 0) ≤
      p ω * (1 + (6 / ctK) * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0) := by
    intro ω
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hp ω)
    calc ∑ l ∈ range Lm,
          (if Ob l (F l ω) ∧ Bc p F J α c2 u0 l (F l ω) ∧ Tl l ω then (1 : ℝ) else 0)
        ≤ ∑ l ∈ range Lm, ((if Ob l (F l ω) ∧ a l ω < ctK / 3 then (1 : ℝ) else 0)
            + (6 / ctK) * max (a l ω - tinfo p F J l ω) 0) := by
          apply sum_le_sum
          intro l _
          have hnn : 0 ≤ (6 / ctK) * max (a l ω - tinfo p F J l ω) 0 := by positivity
          have hi : 0 ≤ (if Ob l (F l ω) ∧ a l ω < ctK / 3 then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          by_cases h1 : Ob l (F l ω) ∧ Bc p F J α c2 u0 l (F l ω) ∧ Tl l ω
          · rw [if_pos h1]; exact hpoint l ω h1.1 h1.2.2
          · rw [if_neg h1]; linarith
      _ = ∑ l ∈ range Lm, (if Ob l (F l ω) ∧ a l ω < ctK / 3 then (1 : ℝ) else 0)
            + (6 / ctK) * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0 := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ 1 + (6 / ctK) * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0 := by
          linarith [hR ω]
  have hswap : ∑ l ∈ range Lm, ∑ ω, p ω *
      (if Ob l (F l ω) ∧ Bc p F J α c2 u0 l (F l ω) ∧ Tl l ω then (1 : ℝ) else 0) ≤
      ∑ ω, p ω * (1 + (6 / ctK) * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0) := by
    rw [sum_comm]; exact sum_le_sum fun ω _ => hdom ω
  have hfin : ∑ ω, p ω * (1 + (6 / ctK) * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0) ≤
      1 + (6 / ctK) * ∑ ω, p ω * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0 := by
    simp only [mul_add, mul_one, sum_add_distrib]
    have : ∑ ω, p ω * ((6 / ctK) * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0) =
        (6 / ctK) * ∑ ω, p ω * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0 := by
      rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
    linarith
  have key : (α / 4) * ∑ l ∈ range Lm, ∑ h,
      (if Ob l h ∧ Bc p F J α c2 u0 l h then PH p F l h else 0)
      ≤ 1 + (6 / ctK) * ∑ ω, p ω * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0 :=
    le_trans hsumseg (le_trans hswap hfin)
  have h4 : (0 : ℝ) < α / 4 := by positivity
  calc ∑ l ∈ range Lm, ∑ h, (if Ob l h ∧ Bc p F J α c2 u0 l h then PH p F l h else 0)
      = (4 / α) * ((α / 4) *
          ∑ l ∈ range Lm, ∑ h, (if Ob l h ∧ Bc p F J α c2 u0 l h then PH p F l h else 0)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

open Classical in
/-- (6.8), bookkeeping of the scale D (as `eq6_8_D`), with the failures of (5.7) counted only on the
`𝒪`-cells: `Σ_l Σ_h [Oc ∧ 𝓑_l] Pr ≤ PB`. -/
theorem eq6_8_D_O (hp : ∀ ω, 0 ≤ p ω) (Lm : ℕ) (α c2 C Dmax : ℝ) (hC : 0 ≤ C) (hDm0 : 0 ≤ Dmax)
    (Dl : ℕ → Hc → ℝ) (hD0 : ∀ l h, 0 ≤ Dl l h) (hDmax : ∀ l h, Dl l h ≤ Dmax)
    (Oc good : ℕ → Hc → Prop) (eNG PB : ℝ)
    (hNG : ∑ l ∈ range Lm, ∑ h,
      (if Oc l h ∧ ¬ good l h then PH p F l h * Dl l h else 0) ≤ eNG)
    (hPB : ∑ l ∈ range Lm, ∑ h,
      (if Oc l h ∧ Bc p F J α c2 (fun l h => C * Dl l h / 2) l h then PH p F l h else 0) ≤ PB) :
    (C / 2) * (∑ l ∈ range Lm, ∑ h, (if Oc l h then PH p F l h * Dl l h else 0) - eNG - Dmax * PB)
      ≤ ∑ l ∈ range Lm, ∑ h, (if good l h ∧ ¬ Bc p F J α c2 (fun l h => C * Dl l h / 2) l h
          then PH p F l h * (C * Dl l h / 2) else 0) := by
  set B := Bc p F J α c2 (fun l h => C * Dl l h / 2) with hBdef
  have hterm : ∀ l h, (if Oc l h then PH p F l h * Dl l h else 0) ≤
      (if good l h ∧ ¬ B l h then PH p F l h * Dl l h else 0)
        + (if Oc l h ∧ ¬ good l h then PH p F l h * Dl l h else 0)
        + Dmax * (if Oc l h ∧ B l h then PH p F l h else 0) := by
    intro l h
    have hPH := PH_nonneg F hp l h
    have hPD : 0 ≤ PH p F l h * Dl l h := mul_nonneg hPH (hD0 l h)
    have hDm : PH p F l h * Dl l h ≤ Dmax * PH p F l h := by
      rw [mul_comm Dmax]; exact mul_le_mul_of_nonneg_left (hDmax l h) hPH
    have hDm0 : 0 ≤ Dmax := le_trans (hD0 l h) (hDmax l h)
    by_cases hO : Oc l h <;> by_cases hg : good l h <;> by_cases hb : B l h <;>
      simp [hO, hg, hb] <;> nlinarith
  have hsum := sum_le_sum fun l (_ : l ∈ range Lm) => sum_le_sum fun h (_ : h ∈ univ) => hterm l h
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have e : ∑ l ∈ range Lm, ∑ h, (if good l h ∧ ¬ B l h then PH p F l h * (C * Dl l h / 2) else 0)
      = (C / 2) * ∑ l ∈ range Lm, ∑ h, (if good l h ∧ ¬ B l h then PH p F l h * Dl l h else 0) := by
    rw [mul_sum]; refine sum_congr rfl fun l _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun h _ => ?_
    split_ifs <;> ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have := mul_le_mul_of_nonneg_left hPB hDm0
  linarith

open Classical in
/-- **(6.8) in the finite model, with the short segments counted only after `𝒪`** (as `eq6_8`): the
hypothesis `hR` asks that on every path at most one `𝒪`-cell is followed by an angular step with
original information `a < c_t K/3` (§6.4: "at most one such next segment on each path is short";
the next segment of an `𝒪`-segment exists and is complete unless it is the last one). -/
theorem eq6_8_O (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω ≤ 1) (Lm : ℕ) (q Cq c3 c5 α c2 C Dmax ctK : ℝ)
    (hq : 0 < q) (hCq : 1 ≤ Cq) (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2)
    (hC : 0 ≤ C) (hDm0 : 0 ≤ Dmax) (hctK : 0 < ctK) (hthr : c2 * (C * Dmax / 2) < ctK / 6)
    (Dl : ℕ → Hc → ℝ) (hD0 : ∀ l h, 0 ≤ Dl l h) (hDmax : ∀ l h, Dl l h ≤ Dmax)
    (Oc good : ℕ → Hc → Prop) (eNG : ℝ)
    (hNG : ∑ l ∈ range Lm, ∑ h,
      (if Oc l h ∧ ¬ good l h then PH p F l h * Dl l h else 0) ≤ eNG)
    (a : ℕ → Ω → ℝ)
    (hR : ∀ ω, ∑ l ∈ range Lm, (if Oc l (F l ω) ∧ a l ω < ctK / 3 then (1 : ℝ) else 0) ≤ 1)
    (h10 : ∀ l < Lm, ∀ h, 0 < PH p F l h → 0 < rI l h ∧ (∀ j, 0 ≤ rJ l h j) ∧
      (∀ j, 0 < cpr p F J l h j → 0 < rJ l h j) ∧
      ∑ j with 0 < cpr p F J l h j, rJ l h j ^ q ≤ Cq * rI l h ^ q)
    (hgood : ∀ l < Lm, ∀ h, 0 < PH p F l h → good l h →
      DispAt p F α (fun l h => C * Dl l h / 2) l h)
    (hL5 : ∀ l < Lm, ∀ h, 0 < PH p F l h → good l h →
      DispAt p F α (fun l h => C * Dl l h / 2) l h →
      ¬ Bc p F J α c2 (fun l h => C * Dl l h / 2) l h →
      (1 / q) * Ent p F J l h + c3 * (C * Dl l h / 2) - c5 ≤
        ∑ j, cpr p F J l h j * cst rI rJ l h j) :
    (1 / q) * Etot p F J Lm - Lm * ((1 / q) * logb 2 Cq + c5)
        + c3 * ((C / 2) * (∑ l ∈ range Lm, ∑ h, (if Oc l h then PH p F l h * Dl l h else 0)
            - eNG - Dmax * ((4 / α) * (1 + (6 / ctK) *
              ∑ ω, p ω * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0))))
      ≤ AngCost p F J rI rJ Lm := by
  set u0 : ℕ → Hc → ℝ := fun l h => C * Dl l h / 2 with hu0
  have hcells := eq6_8_cells F J rI rJ hp hp1 Lm q Cq c3 c5 α c2 hq hCq hc5 u0 good h10 hgood hL5
  have hthr' : ∀ l h, c2 * u0 l h < ctK / 6 := by
    intro l h
    have : c2 * u0 l h ≤ c2 * (C * Dmax / 2) := by
      apply mul_le_mul_of_nonneg_left _ hc2
      simp only [hu0]
      have := mul_le_mul_of_nonneg_left (hDmax l h) hC
      linarith
    linarith
  have hB := eq6_8_B_O F J hp hp1 Lm α c2 ctK hα hctK u0 a Oc hR hthr'
  have hD := eq6_8_D_O F J hp Lm α c2 C Dmax hC hDm0 Dl hD0 hDmax Oc good eNG _ hNG hB
  have := mul_le_mul_of_nonneg_left hD hc3
  linarith

end StepsO

end Halving.LowerBound
