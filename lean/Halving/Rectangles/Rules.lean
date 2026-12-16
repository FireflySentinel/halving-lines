module

public import Halving.Rectangles.Prob

/-!
# §6.1: the form of the history atoms, and the scales of §6.1

**Atoms.**  The end angle cells after `l` segments are functions `cell l : Y → C` of the slope,
nested (`cell l s = parent l (cell (l+1) s)`).  The record of segment `l+1` (vertical cell,
selection, leaf, extra layers, category) is computed from the previous history, the point and the
new end angle cell, with the random shifts and scales fixed in advance.  Then the history after
`l` segments is `(cell l s, Rec l p (cell l s))`, so each of its atoms is `{S ∈ I} ∩ {P ∈ U}`, and
given the atom and `P` the slope has the law given `P` and `S ∈ I` (`hist_eq_iff`,
`cond_slope_eq`, `atom_of_rule`).

**The scales of §6.1.**  `D_h = δK 2^{-h}` for `h < R`, `ℙ(D = D_h) = 1/(Z D_h)` with `Z = ∑ 1/D_h`;
this is a probability distribution with mean `D̄ = R/Z`, and `δK 2^{-(R-1)} ≤ D_h ≤ δK`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Halving
namespace Rectangles

open Finset

/-- The rule producing the records of §6.1. -/
structure RecRule (X Y C R : Type*) where
  cell : ℕ → Y → C
  parent : ℕ → C → C
  cell_parent : ∀ l s, cell l s = parent l (cell (l + 1) s)
  newRec : ℕ → C × List R → X → C → R

namespace RecRule

variable {X Y C R : Type*} (ρ : RecRule X Y C R)

/-- The records after `l` segments of the path of a flag `(p, s)`. -/
def recs : ℕ → X → Y → List R
  | 0, _, _ => []
  | l + 1, p, s => recs l p s ++ [ρ.newRec l (ρ.cell l s, recs l p s) p (ρ.cell (l + 1) s)]

/-- The history after `l` segments: end angle cell and records. -/
def hist (l : ℕ) (p : X) (s : Y) : C × List R := (ρ.cell l s, ρ.recs l p s)

/-- The records as a function of the point and the current end angle cell. -/
def Rec : ℕ → X → C → List R
  | 0, _, _ => []
  | l + 1, p, c => Rec l p (ρ.parent l c) ++
      [ρ.newRec l (ρ.parent l c, Rec l p (ρ.parent l c)) p c]

/-- **§6.1, by induction over the segments:** the records are a function of the point and the
current end angle cell. -/
theorem recs_eq (l : ℕ) (p : X) (s : Y) : ρ.recs l p s = ρ.Rec l p (ρ.cell l s) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [recs, Rec, ih, ← ρ.cell_parent l s]

/-- The label set `U` of the atom of `(p, c)`. -/
def labelSet (l : ℕ) (p : X) (c : C) : Set X := {p' | ρ.Rec l p' c = ρ.Rec l p c}

/-- **Every atom of the history is `{S ∈ I} ∩ {P ∈ U}`.** -/
theorem hist_eq_iff (l : ℕ) (p p' : X) (s s' : Y) :
    ρ.hist l p' s' = ρ.hist l p s ↔
      (s' ∈ {t | ρ.cell l t = ρ.cell l s} ∧ p' ∈ ρ.labelSet l p (ρ.cell l s)) := by
  unfold hist labelSet
  simp only [Prod.mk.injEq, ρ.recs_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rwa [h1] at h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h1]; exact h2⟩

variable {Ω : Type*} [Fintype Ω] [DecidableEq C] [DecidableEq R] [DecidableEq X]

/-- **Conditional slope law.**  Inside an atom, further conditioning on `P = p₀` (with `p₀` in the
label set) gives the same event as conditioning on `P = p₀` and the end angle cell; hence the
slope has the law given `P` and `S ∈ I`. -/
theorem cond_slope_eq (P : Ω → X) (S : Ω → Y) (l : ℕ) (ω₀ : Ω) (p₀ : X)
    (hp₀ : p₀ ∈ ρ.labelSet l (P ω₀) (ρ.cell l (S ω₀))) (B : Y → Prop) [DecidablePred B] :
    univ.filter (fun ω => ρ.hist l (P ω) (S ω) = ρ.hist l (P ω₀) (S ω₀) ∧ P ω = p₀ ∧ B (S ω))
      = univ.filter (fun ω => ρ.cell l (S ω) = ρ.cell l (S ω₀) ∧ P ω = p₀ ∧ B (S ω)) := by
  ext ω
  simp only [mem_filter, mem_univ, true_and, ρ.hist_eq_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, h2, h3⟩
    rw [h2]; exact hp₀

/-- The ratio form of `cond_slope_eq`. -/
theorem cond_slope_ratio_eq (μ : Ω → ℝ) (P : Ω → X) (S : Ω → Y) (l : ℕ) (ω₀ : Ω) (p₀ : X)
    (hp₀ : p₀ ∈ ρ.labelSet l (P ω₀) (ρ.cell l (S ω₀))) (B : Y → Prop) [DecidablePred B] :
    (∑ ω ∈ univ.filter (fun ω => ρ.hist l (P ω) (S ω) = ρ.hist l (P ω₀) (S ω₀) ∧ P ω = p₀
        ∧ B (S ω)), μ ω) /
      (∑ ω ∈ univ.filter (fun ω => ρ.hist l (P ω) (S ω) = ρ.hist l (P ω₀) (S ω₀) ∧ P ω = p₀
        ∧ True), μ ω)
    = (∑ ω ∈ univ.filter (fun ω => ρ.cell l (S ω) = ρ.cell l (S ω₀) ∧ P ω = p₀ ∧ B (S ω)), μ ω) /
      (∑ ω ∈ univ.filter (fun ω => ρ.cell l (S ω) = ρ.cell l (S ω₀) ∧ P ω = p₀ ∧ True), μ ω) := by
  rw [ρ.cond_slope_eq P S l ω₀ p₀ hp₀ B, ρ.cond_slope_eq P S l ω₀ p₀ hp₀ (fun _ => True)]

/-- **The atom form used in §6.2.**  If the history after `n` segments is `hist n`, its atoms are
`{S ∈ I_f} ∩ {P ∈ U_f}` with `I_f = {cell n = cell n (S ω)}` and `U_f` the label set. -/
theorem atom_of_rule {K : Type*} (obs : Ω → K) (P : Ω → X) (S : Ω → Y) (n : ℕ)
    (hobs : ∀ ω ω', obs ω' = obs ω ↔ ρ.hist n (P ω') (S ω') = ρ.hist n (P ω) (S ω)) (ω ω' : Ω) :
    obs ω' = obs ω ↔ (S ω' ∈ {t | ρ.cell n t = ρ.cell n (S ω)} ∧
      P ω' ∈ ρ.labelSet n (P ω) (ρ.cell n (S ω))) := by
  rw [hobs, ρ.hist_eq_iff]

end RecRule

/-! ## The scales of §6.1 -/

section Scales

variable (δK : ℝ) (R : ℕ)

/-- `D_h = δK 2^{-h}`. -/
noncomputable def Dh (h : ℕ) : ℝ := δK / 2 ^ h

/-- `Z = ∑_{h<R} 1/D_h`. -/
noncomputable def Zsc : ℝ := ∑ h ∈ range R, 1 / Dh δK h

/-- `ℙ(D = D_h) = 1 / (Z D_h)`. -/
noncomputable def prD (h : ℕ) : ℝ := 1 / (Zsc δK R * Dh δK h)

/-- `D̄ = R / Z`. -/
noncomputable def Dbar : ℝ := R / Zsc δK R

variable {δK R}

theorem Dh_pos (hδK : 0 < δK) (h : ℕ) : 0 < Dh δK h := div_pos hδK (by positivity)

theorem Zsc_eq (hδK : 0 < δK) : Zsc δK R = (2 ^ R - 1) / δK := by
  unfold Zsc Dh
  have : ∀ h ∈ range R, 1 / (δK / 2 ^ h) = (2 : ℝ) ^ h / δK := by
    intro h _; field_simp
  rw [sum_congr rfl this, ← sum_div]
  congr 1
  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num

theorem Zsc_pos (hδK : 0 < δK) (hR : 1 ≤ R) : 0 < Zsc δK R := by
  rw [Zsc_eq hδK]
  apply div_pos _ hδK
  have : (2 : ℝ) ≤ 2 ^ R := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ R := pow_le_pow_right₀ (by norm_num) hR
  linarith

/-- **The scale distribution of §6.1 is a probability distribution.** -/
theorem sum_prD (hδK : 0 < δK) (hR : 1 ≤ R) : ∑ h ∈ range R, prD δK R h = 1 := by
  unfold prD
  have hZ := Zsc_pos hδK hR
  have : ∀ h ∈ range R, 1 / (Zsc δK R * Dh δK h) = (1 / Dh δK h) / Zsc δK R := by
    intro h _
    have := Dh_pos hδK h
    field_simp
  rw [sum_congr rfl this, ← sum_div]
  exact div_self hZ.ne'

theorem prD_pos (hδK : 0 < δK) (hR : 1 ≤ R) (h : ℕ) : 0 < prD δK R h :=
  div_pos one_pos (mul_pos (Zsc_pos hδK hR) (Dh_pos hδK h))

/-- **The mean scale is `D̄ = R/Z`.** -/
theorem expect_D (hδK : 0 < δK) (hR : 1 ≤ R) :
    ∑ h ∈ range R, prD δK R h * Dh δK h = Dbar δK R := by
  unfold prD Dbar
  have hZ := Zsc_pos hδK hR
  have : ∀ h ∈ range R, 1 / (Zsc δK R * Dh δK h) * Dh δK h = 1 / Zsc δK R := by
    intro h _
    have := Dh_pos hδK h
    field_simp
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  ring

theorem Dh_le (hδK : 0 < δK) (h : ℕ) : Dh δK h ≤ δK := by
  unfold Dh
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  nlinarith

theorem le_Dh (hδK : 0 < δK) {h : ℕ} (hh : h < R) : δK / 2 ^ (R - 1) ≤ Dh δK h := by
  unfold Dh
  apply div_le_div_of_nonneg_left hδK.le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Scales

end Rectangles
end Halving
