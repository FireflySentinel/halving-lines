module

public import Halving.Prop6_2.Pairing
public import Halving.Packing

/-!
# Proposition 6.2 (prop:upper): `ℋ ≤ ζ W_*`

Proposition 6.2 and its proof, on the concrete model: the process of §6.1
(`Process.Proc`), the random choices as a finite family `π : Θ → Proc` with weights `pθ` in which the
scale of every segment can be resampled independently (`HorizInfo.Avg`), and `ℋ` the `Hsum` of
`Halving/Packing.lean` averaged over the family (`avg_Hsum_horizInfo` identifies it with `HorizInfo.Hsum`).

The horizontal weight is split as in the proof:
1. the first exclusion `|x_P - (x_j + 2^{-j-1})| < κ_x 2^{-j}` (`NearMid`): Lemma 2.6, explicit
   hypothesis `hNear` (the form of `HorizInfo.Hbad_nearMid_le`);
2. the labels with `-log σ(e) > a_l + νK` (`BeBig`): `Hbad_beBig_le` (Lemma 2.5, the binary label,
   Markov for `v_l`, the scale is independent of the event);
3. `f ∈ ℰ`: `Hbad_indep_le` (at most `C D̄ ε` per starting history);
4. `j ∈ 𝒳(f)`: `Hbad_X_le` (the different stopping thresholds, `Σ_{D_h ≥ u_j/C} u_j/(Z D_h) ≤ 2C/Z`);
5. the remaining samples: `Hbad_rest_le` (`Prop6_2.rest_le`, `Halving/Prop6_2/Pairing.lean`: the opposite half, first case
   `≤ 1/ln 2` per starting history, second case `≤ C_B/ln 2` by Proposition 3.1).

`prop6_2_bound` gives the explicit bound, `prop6_2` the statement `ℋ ≤ ζ W_*` once the six terms
of the final display of the proof are at most `ζ/6` each, `prop6_2_terms` shows that the terms
depending on `R` and `K` become small for `R` and then `K` large (`δK = δ K`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Prop6_2

open Finset Process HorizInfo

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-! ## `u_j` in flag form and the horizontal weight -/

/-- `u_j = -log₂ σ_e(X_{j+1}(P) | Q_j(P))` in flag form. -/
def uF (π : Proc N Φ C) (l : ℕ) (g : Φ) (j : ℕ) : ℝ :=
  -Real.logb 2 ((∑ x ∈ sameV π l g j, π.μ x) / ∑ x ∈ Eq3_7.Qat π l g j, π.μ x)

theorem uInfo_eq_uF {π : Proc N Φ C} (hH : π.Hyp) {l : ℕ} {g : Φ} (hs : π.selected l g)
    (j : ℕ) : Proc.uInfo hH l g j = uF π l g j := by
  rw [Eq3_7.uInfo_eq, Eq3_7.px_eq hH hs]; rfl

theorem uF_nonneg {π : Proc N Φ C} {l : ℕ} {g : Φ} (hs : π.selected l g) (j : ℕ) :
    0 ≤ uF π l g j := by
  unfold uF
  have h1 : 0 < ∑ x ∈ sameV π l g j, π.μ x :=
    lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun x _ => (π.μ_pos x).le) (self_mem_sameV' hs j))
  have h2 : ∑ x ∈ sameV π l g j, π.μ x ≤ ∑ x ∈ Eq3_7.Qat π l g j, π.μ x :=
    sum_le_sum_of_subset_of_nonneg (Eq3_7.sameV_sub l g j) (fun x _ _ => (π.μ_pos x).le)
  have h3 : (∑ x ∈ sameV π l g j, π.μ x) / ∑ x ∈ Eq3_7.Qat π l g j, π.μ x ≤ 1 :=
    (div_le_one (lt_of_lt_of_le h1 h2)).2 h2
  have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (div_pos h1 (lt_of_lt_of_le h1 h2)).le h3
  linarith

theorem uF_ss {l : ℕ} {π₁ π₂ : Proc N Φ C} (hS : SameShift l π₁ π₂) : uF π₁ l = uF π₂ l := by
  funext g j
  unfold uF
  rw [Eq3_7.ss_sameV hS, Eq3_7.ss_Qat hS, Eq3_7.ss_μ hS]

theorem hw_nonneg {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : 0 ≤ hw hH l g j := by
  unfold hw
  split_ifs with h
  · exact (Eq3_7.uInfo_bounds hH h.1 h.2).1
  · exact le_rfl

theorem hw_le_uF {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) :
    hw hH l g j ≤ if π.selected l g ∧ uF π l g j ≤ π.Cc * π.Dsc l g then uF π l g j else 0 := by
  unfold hw
  by_cases h : Proc.Regular hH l g ∧ j < Proc.leafDepth hH l g
  · rw [if_pos h]
    have hb := Eq3_7.uInfo_bounds hH h.1 h.2
    rw [uInfo_eq_uF hH h.1.1] at hb ⊢
    rw [if_pos ⟨h.1.1, hb.2⟩]
  · rw [if_neg h]
    split_ifs with h'
    · exact uF_nonneg h'.1 j
    · exact le_rfl

/-! ## `ℋ` of `Halving/Packing.lean` -/

/-- **`ℋ` of `Halving/Packing.lean`**, averaged over the random choices, is the global sum
`HorizInfo.Hsum` (with `J` bounding all leaf depths). -/
theorem avg_Hsum_horizInfo {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C)
    (hH : ∀ θ, (π θ).Hyp) (n J : ℕ) (hJ : ∀ θ l g, Proc.leafDepth (hH θ) l g ≤ J) :
    Packing.avg pθ (fun θ => Packing.Hsum (hH θ) n) = HorizInfo.Hsum pθ π hH n J := by
  unfold Packing.avg Packing.Hsum Packing.Ex HorizInfo.Hsum
  refine sum_congr rfl fun θ _ => congrArg (pθ θ * ·) (sum_congr rfl fun g _ =>
    congrArg ((π θ).μ g * ·) (sum_congr rfl fun l _ => ?_))
  unfold hw
  by_cases hr : Proc.Regular (hH θ) l g
  · rw [if_pos hr]
    have e : (range J).filter (fun j => Proc.Regular (hH θ) l g ∧ j < Proc.leafDepth (hH θ) l g) =
        range (Proc.leafDepth (hH θ) l g) := by
      ext j
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨-, -, h⟩; exact h
      · intro h; exact ⟨lt_of_lt_of_le h (hJ θ l g), hr, h⟩
    rw [← sum_filter, e]
  · rw [if_neg hr]
    symm
    exact sum_eq_zero fun j _ => by rw [if_neg (fun h => hr h.1)]

/-! ## The split of the horizontal weight -/

/-- The weighted sum over ¤(θ, f, l, j)¤. -/
def Sm {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (L J : ℕ)
    (F : Θ → ℕ → Φ → ℕ → ℝ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L, ∑ j ∈ range J, F θ l g j

theorem Sm_add5 {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (L J : ℕ)
    (a b c d e : Θ → ℕ → Φ → ℕ → ℝ) :
    Sm pθ π L J (fun θ l g j => a θ l g j + b θ l g j + c θ l g j + d θ l g j + e θ l g j) =
      Sm pθ π L J a + Sm pθ π L J b + Sm pθ π L J c + Sm pθ π L J d + Sm pθ π L J e := by
  unfold Sm
  simp only [sum_add_distrib, mul_add]

theorem Sm_mono {Θ : Type} [Fintype Θ] {pθ : Θ → ℝ} (hp : ∀ θ, 0 ≤ pθ θ) (π : Θ → Proc N Φ C)
    (L J : ℕ) {F G : Θ → ℕ → Φ → ℕ → ℝ} (h : ∀ θ l g j, F θ l g j ≤ G θ l g j) :
    Sm pθ π L J F ≤ Sm pθ π L J G := by
  unfold Sm
  exact sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => sum_le_sum fun j _ => h θ l g j)
      ((π θ).μ_pos g).le) (hp θ)

theorem Hsum_le_split {Θ : Type} [Fintype Θ] {pθ : Θ → ℝ} {π : Θ → Proc N Φ C}
    {hH : ∀ θ, (π θ).Hyp} (hp : ∀ θ, 0 ≤ pθ θ) (L J : ℕ)
    (D1 D2 D3 D4 D5 : Θ → ℕ → Φ → ℕ → Prop)
    (h5 : ∀ θ l g j, ¬ D1 θ l g j → ¬ D2 θ l g j → ¬ D3 θ l g j → ¬ D4 θ l g j → D5 θ l g j) :
    HorizInfo.Hsum pθ π hH L J ≤ Hbad pθ π hH L J D1 + Hbad pθ π hH L J D2 + Hbad pθ π hH L J D3 +
      Hbad pθ π hH L J D4 + Hbad pθ π hH L J D5 := by
  have key : ∀ θ l g j, hw (hH θ) l g j ≤ (if D1 θ l g j then hw (hH θ) l g j else 0) +
      (if D2 θ l g j then hw (hH θ) l g j else 0) + (if D3 θ l g j then hw (hH θ) l g j else 0) +
      (if D4 θ l g j then hw (hH θ) l g j else 0) + (if D5 θ l g j then hw (hH θ) l g j else 0) := by
    intro θ l g j
    have h0 := hw_nonneg (hH θ) l g j
    have nn : ∀ p : Prop, 0 ≤ (if p then hw (hH θ) l g j else 0) := fun p => by
      split_ifs <;> linarith
    have a1 := nn (D1 θ l g j)
    have a2 := nn (D2 θ l g j)
    have a3 := nn (D3 θ l g j)
    have a4 := nn (D4 θ l g j)
    have a5 := nn (D5 θ l g j)
    by_cases b1 : D1 θ l g j
    · have e : (if D1 θ l g j then hw (hH θ) l g j else 0) = hw (hH θ) l g j := if_pos b1
      linarith
    by_cases b2 : D2 θ l g j
    · have e : (if D2 θ l g j then hw (hH θ) l g j else 0) = hw (hH θ) l g j := if_pos b2
      linarith
    by_cases b3 : D3 θ l g j
    · have e : (if D3 θ l g j then hw (hH θ) l g j else 0) = hw (hH θ) l g j := if_pos b3
      linarith
    by_cases b4 : D4 θ l g j
    · have e : (if D4 θ l g j then hw (hH θ) l g j else 0) = hw (hH θ) l g j := if_pos b4
      linarith
    have e : (if D5 θ l g j then hw (hH θ) l g j else 0) = hw (hH θ) l g j :=
      if_pos (h5 θ l g j b1 b2 b3 b4)
    linarith
  have h1 : HorizInfo.Hsum pθ π hH L J = Sm pθ π L J (fun θ l g j => hw (hH θ) l g j) := rfl
  rw [h1]
  refine (Sm_mono hp π L J key).trans (le_of_eq ?_)
  rw [Sm_add5]
  rfl

/-! ## Events independent of the scale -/

/-- **An event independent of the current `D` carries weight at most `C D̄` times its probability**:
for a predicate `Bd` of the segment that is unchanged when only the scale of the segment changes. -/
theorem Hbad_indep_le {Θ : Type} [Fintype Θ] {pθ : Θ → ℝ} {π : Θ → Proc N Φ C}
    {hH : ∀ θ, (π θ).Hyp} {L J : ℕ} (hAvg : Avg pθ π L) {Cc δK : ℝ} {nR : ℕ}
    (hCc : ∀ θ, (π θ).Cc = Cc) (hδK : ∀ θ, (π θ).δK = δK) (hnR : ∀ θ, (π θ).nR = nR)
    (hC1 : 1 ≤ Cc) (hδ : 0 < δK) (Bd : Proc N Φ C → ℕ → Φ → Prop)
    (hinv : ∀ l (π₁ π₂ : Proc N Φ C), SameShift l π₁ π₂ → Bd π₁ l = Bd π₂ l) :
    Hbad pθ π hH L J (fun θ l g j => Bd (π θ) l g) ≤
      Cc * Rectangles.Dbar δK nR * ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L,
        (if Bd (π θ) l g ∧ (π θ).selected l g then (1 : ℝ) else 0) := by
  have h1 : Hbad pθ π hH L J (fun θ l g j => Bd (π θ) l g) ≤
      ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L,
        (if Bd (π θ) l g ∧ (π θ).selected l g then (π θ).Cc * (π θ).Dsc l g else 0) := by
    unfold Hbad
    refine sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) ((π θ).μ_pos g).le) (hAvg.nonneg θ)
    have hs := LabelExcl.sum_hw_le (π θ) (hH θ) (by rw [hδK θ]; exact hδ.le) (by rw [hCc θ]; linarith)
      l g J
    by_cases hB : Bd (π θ) l g
    · simp only [hB, if_true, true_and]
      exact hs
    · simp only [hB, if_false, false_and, sum_const_zero, le_refl]
  have key : ∀ g, ∀ l ∈ range L,
      ∑ θ, pθ θ * ((π θ).μ g * (if Bd (π θ) l g ∧ (π θ).selected l g then
        (π θ).Cc * (π θ).Dsc l g else 0)) =
      ∑ θ, pθ θ * ((π θ).μ g * (if Bd (π θ) l g ∧ (π θ).selected l g then
        Cc * Rectangles.Dbar δK nR else 0)) := by
    intro g l hl
    have hSI : SegInv l (fun π' : Proc N Φ C => π'.μ g *
        (if Bd π' l g ∧ π'.selected l g then π'.Cc * π'.Dsc l g else 0)) := by
      intro π₁ π₂ h
      show π₁.μ g * (if Bd π₁ l g ∧ π₁.selected l g then π₁.Cc * π₁.Dsc l g else 0) =
        π₂.μ g * (if Bd π₂ l g ∧ π₂.selected l g then π₂.Cc * π₂.Dsc l g else 0)
      rw [LabelExcl.μ_eq_of_same h, LabelExcl.Dsc_eq_of_same h, congrArg Params.Cc h.params,
        hinv l π₁ π₂ h.toSameShift]
      have hb : (Bd π₂ l g ∧ π₁.selected l g) ↔ (Bd π₂ l g ∧ π₂.selected l g) :=
        and_congr Iff.rfl (LabelExcl.selected_iff_of_same h g)
      by_cases hc : Bd π₂ l g ∧ π₁.selected l g
      · rw [if_pos hc, if_pos (hb.1 hc)]
      · rw [if_neg hc, if_neg (fun h' => hc (hb.2 h'))]
    refine (hAvg.resample l (mem_range.1 hl) _ hSI).trans ?_
    refine sum_congr rfl fun θ _ => ?_
    congr 1
    have e : ∀ s : Fin (π θ).nR, Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) *
        ((updS (π θ) l s).μ g * (if Bd (updS (π θ) l s) l g ∧ (updS (π θ) l s).selected l g then
          (updS (π θ) l s).Cc * (updS (π θ) l s).Dsc l g else 0)) =
        (π θ).μ g * (if Bd (π θ) l g ∧ (π θ).selected l g then
          (π θ).Cc * (Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) * Rectangles.Dh (π θ).δK (s : ℕ)) else 0) := by
      intro s
      have hS := Eq3_7.sameShift_updS (π θ) l s
      rw [hinv l _ _ hS, LabelExcl.Dsc_updS, Eq3_7.ss_μ hS, Eq3_7.ss_selected hS]
      show Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) * ((π θ).μ g *
        (if Bd (π θ) l g ∧ (π θ).selected l g then (π θ).Cc * Rectangles.Dh (π θ).δK (s : ℕ) else 0)) = _
      split_ifs <;> ring
    rw [sum_congr rfl fun s _ => e s]
    by_cases hb : Bd (π θ) l g ∧ (π θ).selected l g
    · simp only [if_pos hb]
      rw [← mul_sum, ← mul_sum, LabelExcl.sum_prD_Dh (by rw [hδK θ]; exact hδ), hδK θ, hnR θ, hCc θ]
    · simp only [if_neg hb, mul_zero, sum_const_zero]
  calc Hbad pθ π hH L J (fun θ l g j => Bd (π θ) l g)
      ≤ ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L,
          (if Bd (π θ) l g ∧ (π θ).selected l g then (π θ).Cc * (π θ).Dsc l g else 0) := h1
    _ = ∑ g, ∑ l ∈ range L, ∑ θ, pθ θ * ((π θ).μ g *
          (if Bd (π θ) l g ∧ (π θ).selected l g then (π θ).Cc * (π θ).Dsc l g else 0)) :=
        LabelExcl.rearr _ _
    _ = ∑ g, ∑ l ∈ range L, ∑ θ, pθ θ * ((π θ).μ g *
          (if Bd (π θ) l g ∧ (π θ).selected l g then Cc * Rectangles.Dbar δK nR else 0)) :=
        sum_congr rfl fun g _ => sum_congr rfl fun l hl => key g l hl
    _ = ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L,
          (if Bd (π θ) l g ∧ (π θ).selected l g then Cc * Rectangles.Dbar δK nR else 0) :=
        (LabelExcl.rearr _ _).symm
    _ = Cc * Rectangles.Dbar δK nR * ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L,
          (if Bd (π θ) l g ∧ (π θ).selected l g then (1 : ℝ) else 0) := by
        simp only [mul_sum]
        refine sum_congr rfl fun θ _ => sum_congr rfl fun g _ => sum_congr rfl fun l _ => ?_
        split_ifs <;> ring

/-! ## The exceptional depths: the different stopping thresholds -/

/-- **The exceptional depths cost at most `2C/Z` each**: for fixed `f, j` and grids, `u_j` does not
depend on `D` and counts only if `u_j ≤ CD`, so its mean over the scale is at most
`Σ_{D_h ≥ u_j/C} u_j/(Z D_h) ≤ 2C/Z`. -/
theorem Hbad_X_le {Θ : Type} [Fintype Θ] {pθ : Θ → ℝ} {π : Θ → Proc N Φ C}
    {hH : ∀ θ, (π θ).Hyp} {L J : ℕ} (hAvg : Avg pθ π L) {Cc δK : ℝ} {nR : ℕ}
    (hCc : ∀ θ, (π θ).Cc = Cc) (hδK : ∀ θ, (π θ).δK = δK) (hnR : ∀ θ, (π θ).nR = nR)
    (hC1 : 1 ≤ Cc) (hδ : 0 < δK) (hR : 1 ≤ nR) (Xset : Proc N Φ C → ℕ → Φ → Finset ℕ)
    (hinv : ∀ l (π₁ π₂ : Proc N Φ C), SameShift l π₁ π₂ → Xset π₁ l = Xset π₂ l) :
    Hbad pθ π hH L J (fun θ l g j => j ∈ Xset (π θ) l g) ≤
      2 * Cc / Rectangles.Zsc δK nR * ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L,
        ((Xset (π θ) l g).card : ℝ) := by
  set G : Φ → ℕ → Proc N Φ C → ℝ := fun g l π' => π'.μ g * ∑ j ∈ range J,
    (if j ∈ Xset π' l g ∧ π'.selected l g ∧ uF π' l g j ≤ π'.Cc * π'.Dsc l g then uF π' l g j
      else 0) with hGdef
  have h1 : Hbad pθ π hH L J (fun θ l g j => j ∈ Xset (π θ) l g) ≤
      ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L, ∑ j ∈ range J,
        (if j ∈ Xset (π θ) l g ∧ (π θ).selected l g ∧ uF (π θ) l g j ≤ (π θ).Cc * (π θ).Dsc l g
          then uF (π θ) l g j else 0) := by
    unfold Hbad
    refine sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => sum_le_sum fun j _ => ?_)
        ((π θ).μ_pos g).le) (hAvg.nonneg θ)
    by_cases hX : j ∈ Xset (π θ) l g
    · rw [if_pos hX]
      refine (hw_le_uF (hH θ) l g j).trans (le_of_eq ?_)
      by_cases hc : (π θ).selected l g ∧ uF (π θ) l g j ≤ (π θ).Cc * (π θ).Dsc l g
      · rw [if_pos hc, if_pos ⟨hX, hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    · rw [if_neg hX, if_neg (fun h => hX h.1)]
  have key : ∀ g, ∀ l ∈ range L, ∑ θ, pθ θ * G g l (π θ) ≤
      ∑ θ, pθ θ * ((π θ).μ g * (2 * Cc / Rectangles.Zsc δK nR * ((Xset (π θ) l g).card : ℝ))) := by
    intro g l hl
    have hSI : SegInv l (G g l) := by
      intro π₁ π₂ h
      have hS := h.toSameShift
      simp only [hGdef]
      rw [LabelExcl.μ_eq_of_same h, LabelExcl.Dsc_eq_of_same h, congrArg Params.Cc h.params, hinv l π₁ π₂ hS,
        uF_ss hS]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      have hb := LabelExcl.selected_iff_of_same h g
      by_cases hc : j ∈ Xset π₂ l g ∧ π₁.selected l g ∧ uF π₂ l g j ≤ π₂.Cc * π₂.Dsc l g
      · rw [if_pos hc, if_pos ⟨hc.1, hb.1 hc.2.1, hc.2.2⟩]
      · rw [if_neg hc, if_neg (fun h' => hc ⟨h'.1, hb.2 h'.2.1, h'.2.2⟩)]
    rw [hAvg.resample l (mem_range.1 hl) _ hSI]
    refine sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hAvg.nonneg θ)
    have e : ∀ s : Fin (π θ).nR, Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) * G g l (updS (π θ) l s) =
        (π θ).μ g * ∑ j ∈ range J, (if j ∈ Xset (π θ) l g ∧ (π θ).selected l g then
          Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) *
            (if uF (π θ) l g j ≤ (π θ).Cc * Rectangles.Dh (π θ).δK (s : ℕ) then uF (π θ) l g j else 0)
          else 0) := by
      intro s
      have hS := Eq3_7.sameShift_updS (π θ) l s
      simp only [hGdef]
      rw [hinv l _ _ hS, uF_ss hS, LabelExcl.Dsc_updS, Eq3_7.ss_μ hS, Eq3_7.ss_selected hS]
      show Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) * ((π θ).μ g * ∑ j ∈ range J,
        (if j ∈ Xset (π θ) l g ∧ (π θ).selected l g ∧
          uF (π θ) l g j ≤ (π θ).Cc * Rectangles.Dh (π θ).δK (s : ℕ) then uF (π θ) l g j else 0)) = _
      rw [mul_left_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      by_cases h1 : j ∈ Xset (π θ) l g ∧ (π θ).selected l g
      · rw [if_pos h1]
        by_cases h2 : uF (π θ) l g j ≤ (π θ).Cc * Rectangles.Dh (π θ).δK (s : ℕ)
        · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h2]
        · rw [if_neg (fun h => h2 h.2.2), if_neg h2]
      · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1, mul_zero]
    rw [sum_congr rfl fun s _ => e s, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ((π θ).μ_pos g).le
    rw [sum_comm]
    have hδθ : 0 < (π θ).δK := by rw [hδK θ]; exact hδ
    have hRθ : 0 < (π θ).nR := by rw [hnR θ]; omega
    have hCθ : 0 < (π θ).Cc := by rw [hCc θ]; linarith
    calc ∑ j ∈ range J, ∑ s : Fin (π θ).nR, (if j ∈ Xset (π θ) l g ∧ (π θ).selected l g then
          Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) *
            (if uF (π θ) l g j ≤ (π θ).Cc * Rectangles.Dh (π θ).δK (s : ℕ) then uF (π θ) l g j else 0)
          else 0)
        ≤ ∑ j ∈ range J, (if j ∈ Xset (π θ) l g then 2 * (π θ).Cc / Rectangles.Zsc (π θ).δK (π θ).nR
            else 0) := by
          refine sum_le_sum fun j _ => ?_
          by_cases h1 : j ∈ Xset (π θ) l g ∧ (π θ).selected l g
          · simp only [if_pos h1, if_pos h1.1]
            exact Eq3_7.origin_density_fin hδθ hRθ hCθ (uF_nonneg h1.2 j)
              (fun s => uF (π θ) l g j ≤ (π θ).Cc * Rectangles.Dh (π θ).δK (s : ℕ)) (fun s h => h)
          · simp only [if_neg h1, sum_const_zero]
            split_ifs
            · exact div_nonneg (by linarith) (Rectangles.Zsc_pos hδθ (by omega)).le
            · exact le_rfl
      _ = 2 * (π θ).Cc / Rectangles.Zsc (π θ).δK (π θ).nR *
            (((range J).filter (fun j => j ∈ Xset (π θ) l g)).card : ℝ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * Cc / Rectangles.Zsc δK nR * ((Xset (π θ) l g).card : ℝ) := by
          rw [hCc θ, hδK θ, hnR θ]
          refine mul_le_mul_of_nonneg_left ?_
            (div_nonneg (by linarith) (Rectangles.Zsc_pos hδ hR).le)
          exact_mod_cast card_le_card (fun j hj => (mem_filter.1 hj).2)
  calc Hbad pθ π hH L J (fun θ l g j => j ∈ Xset (π θ) l g)
      ≤ ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L, ∑ j ∈ range J,
        (if j ∈ Xset (π θ) l g ∧ (π θ).selected l g ∧ uF (π θ) l g j ≤ (π θ).Cc * (π θ).Dsc l g
          then uF (π θ) l g j else 0) := h1
    _ = ∑ g, ∑ l ∈ range L, ∑ θ, pθ θ * G g l (π θ) := by
        rw [LabelExcl.rearr]
    _ ≤ ∑ g, ∑ l ∈ range L, ∑ θ, pθ θ *
          ((π θ).μ g * (2 * Cc / Rectangles.Zsc δK nR * ((Xset (π θ) l g).card : ℝ))) :=
        sum_le_sum fun g _ => sum_le_sum fun l hl => key g l hl
    _ = 2 * Cc / Rectangles.Zsc δK nR * ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L,
          ((Xset (π θ) l g).card : ℝ) := by
        rw [← LabelExcl.rearr]
        simp only [mul_sum]
        refine sum_congr rfl fun θ _ => sum_congr rfl fun g _ => sum_congr rfl fun l _ => ?_
        ring

/-! ## The remaining samples -/

theorem Hbad_rest_le {Θ : Type} [Fintype Θ] {pθ : Θ → ℝ} {π : Θ → Proc N Φ C}
    {hH : ∀ θ, (π θ).Hyp} {L J : ℕ} (hAvg : Avg pθ π L) {T : Segments.FlagTree Φ} {dep : C → ℕ}
    {ν Λ κx K ca : ℝ} {Eset : Proc N Φ C → ℕ → Φ → Prop}
    {Xset : Proc N Φ C → ℕ → Φ → Finset ℕ} (hP : ∀ θ, Prop31At (π θ) T dep ν Λ κx K Eset Xset)
    (ha : ∀ θ l g, (π θ).selected l g → aSeg (π θ) T dep l g ≤ ca * K) (hνK : 0 < ν * K)
    (hC : ∀ θ, 0 ≤ (π θ).Cc) (hδ : ∀ θ, 0 < (π θ).δK) (hδν : ∀ θ, (π θ).δK ≤ ν * K)
    (hΛ : ∀ θ, ca * K + ν * K + ((π θ).Cc + 1) * (π θ).δK ≤ Λ * K) :
    Hbad pθ π hH L J (fun θ l g j => Rest (π θ) T dep ν κx K Eset Xset l g j) ≤
      1 / Real.log 2 * (ENsel pθ π L + ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L,
        ((Xset (π θ) l g).card : ℝ)) := by
  have hstep : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range L, ∑ j ∈ range J,
      (if Rest (π θ) T dep ν κx K Eset Xset l g j then hw (hH θ) l g j else 0) ≤
      1 / Real.log 2 * ∑ g, (π θ).μ g * ∑ l ∈ range L,
        ((if (π θ).selected l g then (1 : ℝ) else 0) + ((Xset (π θ) l g).card : ℝ)) := by
    intro θ
    calc ∑ g, (π θ).μ g * ∑ l ∈ range L, ∑ j ∈ range J,
          (if Rest (π θ) T dep ν κx K Eset Xset l g j then hw (hH θ) l g j else 0)
        = ∑ l ∈ range L, ∑ g, (π θ).μ g * ∑ j ∈ range J,
          (if Rest (π θ) T dep ν κx K Eset Xset l g j then hw (hH θ) l g j else 0) := by
          simp only [mul_sum]; rw [sum_comm]
      _ ≤ ∑ l ∈ range L, 1 / Real.log 2 * ∑ g, (π θ).μ g *
          ((if (π θ).selected l g then (1 : ℝ) else 0) + ((Xset (π θ) l g).card : ℝ)) :=
          sum_le_sum fun l _ => rest_le (hH θ) (hP θ) l J (ha θ l) hνK (hC θ) (hδ θ) (hδν θ) (hΛ θ)
      _ = 1 / Real.log 2 * ∑ g, (π θ).μ g * ∑ l ∈ range L,
          ((if (π θ).selected l g then (1 : ℝ) else 0) + ((Xset (π θ) l g).card : ℝ)) := by
          rw [← mul_sum]
          congr 1
          simp only [mul_sum]
          rw [sum_comm]
  calc Hbad pθ π hH L J (fun θ l g j => Rest (π θ) T dep ν κx K Eset Xset l g j)
      ≤ ∑ θ, pθ θ * (1 / Real.log 2 * ∑ g, (π θ).μ g * ∑ l ∈ range L,
          ((if (π θ).selected l g then (1 : ℝ) else 0) + ((Xset (π θ) l g).card : ℝ))) := by
        unfold Hbad
        exact sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hstep θ) (hAvg.nonneg θ)
    _ = 1 / Real.log 2 * ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L,
          ((if (π θ).selected l g then (1 : ℝ) else 0) + ((Xset (π θ) l g).card : ℝ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun θ _ => by ring
    _ = 1 / Real.log 2 * (ENsel pθ π L + ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L,
          ((Xset (π θ) l g).card : ℝ)) := by
        congr 1
        unfold ENsel
        simp only [sum_add_distrib, mul_add]

/-! ## Averages of quantities bounded on every segment -/

theorem avg_seg_le {Θ : Type} [Fintype Θ] {pθ : Θ → ℝ} {π : Θ → Proc N Φ C} {L : ℕ}
    (hp : ∀ θ, 0 ≤ pθ θ) (hp1 : ∑ θ, pθ θ = 1) (F : Θ → ℕ → Φ → ℝ) {c : ℝ}
    (hF : ∀ θ, ∀ l < L, ∑ g, (π θ).μ g * F θ l g ≤ c) :
    ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L, F θ l g ≤ L * c := by
  have h : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range L, F θ l g ≤ L * c := by
    intro θ
    calc ∑ g, (π θ).μ g * ∑ l ∈ range L, F θ l g = ∑ l ∈ range L, ∑ g, (π θ).μ g * F θ l g := by
          simp only [mul_sum]; rw [sum_comm]
      _ ≤ ∑ _l ∈ range L, c := sum_le_sum fun l hl => hF θ l (mem_range.1 hl)
      _ = L * c := by rw [sum_const, card_range, nsmul_eq_mul]
  calc ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L, F θ l g ≤ ∑ θ, pθ θ * (L * c) :=
        sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (h θ) (hp θ)
    _ = L * c := by rw [← sum_mul, hp1, one_mul]

theorem ENsel_le {Θ : Type} [Fintype Θ] {pθ : Θ → ℝ} {π : Θ → Proc N Φ C} {L : ℕ}
    (hp : ∀ θ, 0 ≤ pθ θ) (hp1 : ∑ θ, pθ θ = 1) : ENsel pθ π L ≤ L := by
  have := avg_seg_le (π := π) (L := L) hp hp1 (fun θ l g => if (π θ).selected l g then (1 : ℝ) else 0)
    (c := 1) (fun θ l _ => by
      calc ∑ g, (π θ).μ g * (if (π θ).selected l g then (1 : ℝ) else 0) ≤ ∑ g, (π θ).μ g :=
            sum_le_sum fun g _ => by
              have := (π θ).μ_pos g
              split_ifs <;> nlinarith
        _ = 1 := (π θ).μ_sum)
  unfold ENsel
  simpa using this

/-! ## Proposition 6.2 -/

/-- **Proposition 6.2, explicit bound.**  The horizontal weight `ℋ` (averaged over the random
choices) is at most the sum of the five contributions of the proof. -/
theorem prop6_2_bound {Θ : Type} [Fintype Θ] {pθ : Θ → ℝ} {π : Θ → Proc N Φ C}
    {hH : ∀ θ, (π θ).Hyp} {n J : ℕ} (hAvg : Avg pθ π n)
    {T : Segments.FlagTree Φ} {θs : ℝ} {dep : C → ℕ} {ky : C → ℤ} (hL : ∀ θ, Link (π θ) T θs dep ky)
    {Cc δK : ℝ} {nR : ℕ} (hCc : ∀ θ, (π θ).Cc = Cc) (hδK : ∀ θ, (π θ).δK = δK)
    (hnR : ∀ θ, (π θ).nR = nR) (hC1 : 1 ≤ Cc) (hδ : 0 < δK) (hR : 1 ≤ nR)
    {ν K ca Λ κx ε CB ρ1 : ℝ} (hν : 0 < ν) (hK : 0 < K) (hδν : δK ≤ ν * K)
    (ha : ∀ θ l g, (π θ).selected l g → aSeg (π θ) T dep l g ≤ ca * K)
    (hΛ : ca * K + ν * K + (Cc + 1) * δK ≤ Λ * K)
    {Eset : Proc N Φ C → ℕ → Φ → Prop} {Xset : Proc N Φ C → ℕ → Φ → Finset ℕ}
    (hEinv : ∀ l (π₁ π₂ : Proc N Φ C), SameShift l π₁ π₂ → Eset π₁ l = Eset π₂ l)
    (hXinv : ∀ l (π₁ π₂ : Proc N Φ C), SameShift l π₁ π₂ → Xset π₁ l = Xset π₂ l)
    (hEmass : ∀ θ, ∀ l < n, ∑ g, (π θ).μ g * (if Eset (π θ) l g then (1 : ℝ) else 0) ≤ ε)
    (hXmass : ∀ θ, ∀ l < n, ∑ g, (π θ).μ g * ((Xset (π θ) l g).card : ℝ) ≤ CB)
    (hP : ∀ θ, Prop31At (π θ) T dep ν Λ κx K Eset Xset)
    (hNear : Hbad pθ π hH n J (fun θ l g j => NearMid (π θ) κx l g j) ≤ ρ1 * EDsel pθ π n) :
    HorizInfo.Hsum pθ π hH n J ≤ ρ1 * EDsel pθ π n +
      Cc * Rectangles.Dbar δK nR * (n * (3 * (2 : ℝ) ^ (-(ν * K / 3))) + 3 * HorizInfo.Ev pθ π n / (ν * K)) +
      Cc * Rectangles.Dbar δK nR * (n * ε) + 2 * Cc / Rectangles.Zsc δK nR * (n * CB) +
      1 / Real.log 2 * (ENsel pθ π n + n * CB) := by
  have hp := hAvg.nonneg
  have hp1 := hAvg.total
  have hνK : 0 < ν * K := mul_pos hν hK
  have hsplit := Hsum_le_split (hH := hH) hp n J (fun θ l g j => NearMid (π θ) κx l g j)
    (fun θ l g j => BeBig (π θ) T dep ν K l g) (fun θ l g j => Eset (π θ) l g)
    (fun θ l g j => j ∈ Xset (π θ) l g)
    (fun θ l g j => Rest (π θ) T dep ν κx K Eset Xset l g j)
    (fun θ l g j h1 h2 h3 h4 => by unfold Rest; exact ⟨h1, h2, h3, h4⟩)
  have hBB := Hbad_beBig_le (hH := hH) (Jmax := J) hAvg T hL hCc hδK hnR hC1 hδ hR hν hK
  have hEE := Hbad_indep_le (hH := hH) (J := J) hAvg hCc hδK hnR hC1 hδ Eset hEinv
  have hEE' : ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Eset (π θ) l g ∧ (π θ).selected l g then (1 : ℝ) else 0) ≤ n * ε :=
    avg_seg_le hp hp1 _ fun θ l hl => le_trans (sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (by split_ifs with h1 h2 <;> first | exact le_rfl | (exact absurd h1.1 h2) | norm_num)
        ((π θ).μ_pos g).le) (hEmass θ l hl)
  have hXX := Hbad_X_le (hH := hH) (J := J) hAvg hCc hδK hnR hC1 hδ hR Xset hXinv
  have hXc := avg_seg_le (π := π) hp hp1 (fun θ l g => ((Xset (π θ) l g).card : ℝ)) hXmass
  have hRR := Hbad_rest_le (hH := hH) (J := J) hAvg hP ha hνK
    (fun θ => by rw [hCc θ]; linarith) (fun θ => by rw [hδK θ]; exact hδ)
    (fun θ => by rw [hδK θ]; exact hδν) (fun θ => by rw [hCc θ, hδK θ]; exact hΛ)
  have hCD : 0 ≤ Cc * Rectangles.Dbar δK nR :=
    mul_nonneg (by linarith) (div_nonneg (Nat.cast_nonneg _) (Rectangles.Zsc_pos hδ hR).le)
  have hCZ : 0 ≤ 2 * Cc / Rectangles.Zsc δK nR := div_nonneg (by linarith) (Rectangles.Zsc_pos hδ hR).le
  have hl2 : 0 ≤ 1 / Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hE2 := mul_le_mul_of_nonneg_left hEE' hCD
  have hX2 := mul_le_mul_of_nonneg_left hXc hCZ
  have hR2 : 1 / Real.log 2 * (ENsel pθ π n + ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range n,
      ((Xset (π θ) l g).card : ℝ)) ≤ 1 / Real.log 2 * (ENsel pθ π n + n * CB) :=
    mul_le_mul_of_nonneg_left (by linarith) hl2
  linarith

/-- **Proposition 6.2** (prop:upper): `ℋ ≤ ζ W_*` on the concrete model, once the six terms of
the final display of the proof are each at most `ζ/6` (with `W_* = D̄ 𝒩` and at most `C_s 𝒩`
segments). -/
theorem prop6_2 {Θ : Type} [Fintype Θ] {pθ : Θ → ℝ} {π : Θ → Proc N Φ C}
    {hH : ∀ θ, (π θ).Hyp} {n J : ℕ} (hAvg : Avg pθ π n)
    (hJ : ∀ θ l g, Proc.leafDepth (hH θ) l g ≤ J)
    {T : Segments.FlagTree Φ} {θs : ℝ} {dep : C → ℕ} {ky : C → ℤ} (hL : ∀ θ, Link (π θ) T θs dep ky)
    {Cc δK : ℝ} {nR : ℕ} (hCc : ∀ θ, (π θ).Cc = Cc) (hδK : ∀ θ, (π θ).δK = δK)
    (hnR : ∀ θ, (π θ).nR = nR) (hC1 : 1 ≤ Cc) (hδ : 0 < δK) (hR : 1 ≤ nR)
    {ν K ca Λ κx ε CB ρ1 : ℝ} (hν : 0 < ν) (hK : 0 < K) (hδν : δK ≤ ν * K)
    (ha : ∀ θ l g, (π θ).selected l g → aSeg (π θ) T dep l g ≤ ca * K)
    (hΛ : ca * K + ν * K + (Cc + 1) * δK ≤ Λ * K)
    {Eset : Proc N Φ C → ℕ → Φ → Prop} {Xset : Proc N Φ C → ℕ → Φ → Finset ℕ}
    (hEinv : ∀ l (π₁ π₂ : Proc N Φ C), SameShift l π₁ π₂ → Eset π₁ l = Eset π₂ l)
    (hXinv : ∀ l (π₁ π₂ : Proc N Φ C), SameShift l π₁ π₂ → Xset π₁ l = Xset π₂ l)
    (hEmass : ∀ θ, ∀ l < n, ∑ g, (π θ).μ g * (if Eset (π θ) l g then (1 : ℝ) else 0) ≤ ε)
    (hXmass : ∀ θ, ∀ l < n, ∑ g, (π θ).μ g * ((Xset (π θ) l g).card : ℝ) ≤ CB)
    (hP : ∀ θ, Prop31At (π θ) T dep ν Λ κx K Eset Xset)
    (hNear : Hbad pθ π hH n J (fun θ l g j => NearMid (π θ) κx l g j) ≤ ρ1 * EDsel pθ π n)
    {W Ncal Cs Cv ζ : ℝ} (hW : W = Rectangles.Dbar δK nR * Ncal) (hN : 0 < Ncal)
    (hn : (n : ℝ) ≤ Cs * Ncal) (hEv : HorizInfo.Ev pθ π n ≤ Cv * W)
    (hρ1 : 0 ≤ ρ1) (hCB : 0 ≤ CB)
    (h1 : ρ1 * Cs ≤ ζ / 6) (h2 : 3 * Cc * Cs * (2 : ℝ) ^ (-(ν * K / 3)) ≤ ζ / 6)
    (h3 : 3 * Cc * Cv * Rectangles.Dbar δK nR / (ν * K) ≤ ζ / 6) (h4 : Cc * Cs * ε ≤ ζ / 6)
    (h5 : 2 * Cc * CB * Cs / nR ≤ ζ / 6)
    (h6 : Cs * (1 + CB) / (Rectangles.Dbar δK nR * Real.log 2) ≤ ζ / 6) :
    Packing.avg pθ (fun θ => Packing.Hsum (hH θ) n) ≤ ζ * W := by
  rw [avg_Hsum_horizInfo pθ π hH n J hJ]
  have hb := prop6_2_bound hAvg hL hCc hδK hnR hC1 hδ hR hν hK hδν ha hΛ hEinv hXinv hEmass
    hXmass hP hNear
  have hp := hAvg.nonneg
  have hp1 := hAvg.total
  have hZ : 0 < Rectangles.Zsc δK nR := Rectangles.Zsc_pos hδ hR
  set D := Rectangles.Dbar δK nR with hDdef
  have hD : 0 < D := div_pos (by exact_mod_cast hR) hZ
  have hDZ : D * Rectangles.Zsc δK nR = nR := by rw [hDdef]; unfold Rectangles.Dbar; field_simp
  have hEN := ENsel_le (π := π) (L := n) hp hp1
  have hEN0 : 0 ≤ ENsel pθ π n := by
    unfold ENsel
    exact sum_nonneg fun θ _ => mul_nonneg (hp θ) (sum_nonneg fun g _ => mul_nonneg
      ((π θ).μ_pos g).le (sum_nonneg fun l _ => by split_ifs <;> norm_num))
  have hED : EDsel pθ π n = D * ENsel pθ π n := EDsel_eq hAvg hδK hnR hδ hR
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hCs : 0 ≤ Cs := by
    by_contra h; push_neg at h; nlinarith
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hνK : 0 < ν * K := mul_pos hν hK
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC0 : 0 ≤ Cc := by linarith
  -- the six terms
  have t1 : ρ1 * EDsel pθ π n ≤ ζ / 6 * W := by
    rw [hED, hW]
    calc ρ1 * (D * ENsel pθ π n) ≤ ρ1 * (D * (Cs * Ncal)) := by
          apply mul_le_mul_of_nonneg_left _ hρ1
          exact mul_le_mul_of_nonneg_left (hEN.trans hn) hD.le
      _ = ρ1 * Cs * (D * Ncal) := by ring
      _ ≤ ζ / 6 * (D * Ncal) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have t2 : Cc * D * (n * (3 * (2 : ℝ) ^ (-(ν * K / 3)))) ≤ ζ / 6 * W := by
    rw [hW]
    have h2p : 0 ≤ (2 : ℝ) ^ (-(ν * K / 3)) := by positivity
    calc Cc * D * (n * (3 * (2 : ℝ) ^ (-(ν * K / 3))))
        ≤ Cc * D * (Cs * Ncal * (3 * (2 : ℝ) ^ (-(ν * K / 3)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hn (by positivity)
      _ = 3 * Cc * Cs * (2 : ℝ) ^ (-(ν * K / 3)) * (D * Ncal) := by ring
      _ ≤ ζ / 6 * (D * Ncal) := mul_le_mul_of_nonneg_right h2 (by positivity)
  have t3 : Cc * D * (3 * HorizInfo.Ev pθ π n / (ν * K)) ≤ ζ / 6 * W := by
    calc Cc * D * (3 * HorizInfo.Ev pθ π n / (ν * K)) ≤ Cc * D * (3 * (Cv * W) / (ν * K)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right (by linarith) hνK.le
      _ = 3 * Cc * Cv * D / (ν * K) * W := by ring
      _ ≤ ζ / 6 * W := mul_le_mul_of_nonneg_right h3 hW0
  have t4 : Cc * D * (n * ε) ≤ ζ / 6 * W := by
    rw [hW]
    rcases le_or_gt 0 ε with hε | hε
    · calc Cc * D * (n * ε) ≤ Cc * D * (Cs * Ncal * ε) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hn hε
        _ = Cc * Cs * ε * (D * Ncal) := by ring
        _ ≤ ζ / 6 * (D * Ncal) := mul_le_mul_of_nonneg_right h4 (by positivity)
    · have : Cc * D * (n * ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos hn0 hε.le)
      have hζ : 0 ≤ ζ / 6 := le_trans (by positivity) h1
      nlinarith [mul_nonneg hζ (show 0 ≤ D * Ncal by positivity)]
  have t5 : 2 * Cc / Rectangles.Zsc δK nR * (n * CB) ≤ ζ / 6 * W := by
    rw [hW]
    have hnR0 : (0 : ℝ) < nR := by exact_mod_cast hR
    have e : 2 * Cc / Rectangles.Zsc δK nR = 2 * Cc * D / nR := by
      rw [← hDZ]; field_simp
    rw [e]
    calc 2 * Cc * D / nR * (n * CB) ≤ 2 * Cc * D / nR * (Cs * Ncal * CB) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hn hCB
      _ = 2 * Cc * CB * Cs / nR * (D * Ncal) := by ring
      _ ≤ ζ / 6 * (D * Ncal) := mul_le_mul_of_nonneg_right h5 (by positivity)
  have t6 : 1 / Real.log 2 * (ENsel pθ π n + n * CB) ≤ ζ / 6 * W := by
    rw [hW]
    calc 1 / Real.log 2 * (ENsel pθ π n + n * CB) ≤ 1 / Real.log 2 * (Cs * Ncal * (1 + CB)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
      _ = Cs * (1 + CB) / (D * Real.log 2) * (D * Ncal) := by field_simp
      _ ≤ ζ / 6 * (D * Ncal) := mul_le_mul_of_nonneg_right h6 (by positivity)
  linarith

/-! ## The order of the parameters -/

theorem Dbar_le {δK : ℝ} (hδ : 0 < δK) {R : ℕ} (hR : 1 ≤ R) : Rectangles.Dbar δK R ≤ δK := by
  unfold Rectangles.Dbar
  rw [Rectangles.Zsc_eq hδ]
  have h2 : (R : ℝ) + 1 ≤ 2 ^ R := by
    have := Nat.lt_two_pow_self (n := R)
    exact_mod_cast this
  have hpos : (0 : ℝ) < 2 ^ R - 1 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  rw [div_div_eq_mul_div, div_le_iff₀ hpos]
  nlinarith

/-- **The terms depending on `R` and `K`** (`δK = δ K`): for every `ζ > 0` and fixed constants, first
`R` and then `K` large make `2CC_BC_s/R`, `3CC_s 2^{-νK/3}` and `C_s(1+C_B)/(D̄ ln 2)` at most `ζ/6`;
the term `3CC_v D̄/(νK) ≤ 3CC_v δ/ν` is small for small `δ`. -/
theorem prop6_2_terms {ζ Cc CB Cs ν δ : ℝ} (hζ : 0 < ζ) (hC : 0 ≤ Cc) (hCB : 0 ≤ CB)
    (hCs : 0 ≤ Cs) (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → 1 ≤ R ∧ 2 * Cc * CB * Cs / R ≤ ζ / 6 ∧
      ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → 0 < K ∧
        3 * Cc * Cs * (2 : ℝ) ^ (-(ν * K / 3)) ≤ ζ / 6 ∧
        Cs * (1 + CB) / (Rectangles.Dbar (δ * K) R * Real.log 2) ≤ ζ / 6 := by
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (12 * Cc * CB * Cs / ζ)
  refine ⟨R₀ + 1, fun R hR => ⟨by omega, ?_, ?_⟩⟩
  · have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    have hRge : (R₀ : ℝ) + 1 ≤ R := by exact_mod_cast hR
    rw [div_le_iff₀ hRpos]
    have : 12 * Cc * CB * Cs ≤ ζ * R := by
      have h1 := (div_lt_iff₀ hζ).1 hR₀
      nlinarith
    linarith
  · have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hR1 : 1 ≤ R := by omega
    set A := (2 : ℝ) ^ R - 1 with hA
    have hApos : 0 < A := by
      have : (2 : ℝ) ≤ 2 ^ R := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ R := pow_le_pow_right₀ (by norm_num) hR1
      linarith
    have hRr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    set c1 := 9 * Cc * Cs / (ν * Real.log 2) with hc1
    set c2 := Cs * (1 + CB) * A / (δ * R * Real.log 2) with hc2
    have hc1n : 0 ≤ c1 := by positivity
    have hc2n : 0 ≤ c2 := by positivity
    refine ⟨6 * (c1 + c2) / ζ + 1, fun K hK => ?_⟩
    have hK0 : 0 < 6 * (c1 + c2) / ζ + 1 := by positivity
    have hKpos : 0 < K := lt_of_lt_of_le hK0 hK
    have hsmall : ∀ c, 0 ≤ c → c ≤ c1 + c2 → c / K ≤ ζ / 6 := by
      intro c hc hcc
      rw [div_le_iff₀ hKpos]
      have h1 : 6 * (c1 + c2) / ζ ≤ K := by linarith
      rw [div_le_iff₀ hζ] at h1
      nlinarith
    refine ⟨hKpos, ?_, ?_⟩
    · have hexp : 1 + ν * K / 3 * Real.log 2 ≤ (2 : ℝ) ^ (ν * K / 3) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have := Real.add_one_le_exp (Real.log 2 * (ν * K / 3))
        linarith [mul_comm (Real.log 2) (ν * K / 3)]
      have h2pos : 0 < (2 : ℝ) ^ (ν * K / 3) := by positivity
      have hinv : (2 : ℝ) ^ (-(ν * K / 3)) ≤ 3 / (ν * K * Real.log 2) := by
        rw [Real.rpow_neg (by norm_num), inv_eq_one_div, div_le_div_iff₀ h2pos (by positivity)]
        nlinarith
      calc 3 * Cc * Cs * (2 : ℝ) ^ (-(ν * K / 3)) ≤ 3 * Cc * Cs * (3 / (ν * K * Real.log 2)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = c1 / K := by
            rw [hc1]
            field_simp
            try ring
        _ ≤ ζ / 6 := hsmall c1 hc1n (by linarith)
    · have hδK : 0 < δ * K := by positivity
      have hD : Rectangles.Dbar (δ * K) R = R * (δ * K) / A := by
        unfold Rectangles.Dbar
        rw [Rectangles.Zsc_eq hδK, hA]
        field_simp
      rw [hD]
      have e : Cs * (1 + CB) / (R * (δ * K) / A * Real.log 2) = c2 / K := by
        rw [hc2]
        field_simp
        try ring
      rw [e]
      exact hsmall c2 hc2n (by linarith)

end Prop6_2
end Halving
