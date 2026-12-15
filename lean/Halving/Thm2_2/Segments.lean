import Halving.Thm2_2.Hyp

/-!
# Proof of Theorem 2.2: the selected segments (`SelCountStmt`, `ShortStmt`)

See `Halving/Thm2_2/Hyp.lean`.  For every process `π` on the input
`TreeInput.treeInput M σ`:

* `selCount_holds`: once every path ends before unit `b_n`, the expected number of selected
  segments among the first `n` (`Packing.Nsel π n`) is at least the expected number `M.nsel` of
  selected complete segments of the tree model minus one (the §4.3 segment of units `[0, o + 1)` is not a
  segment of the process; a selected segment `l` ends before the last unit, so `l < n`).
* `short_holds`: on every path at most one selected segment is followed by a segment of angle
  information `< ⌊K/2⌋ c_t`, `c_t = min 1 (-log₂(1 - λ₀))`.  The angle information `a_{l+1}` of the
  segment after a selected segment `l` is the actual information of the positions of the units
  `[b_{l+1}, b_{l+1} + K)` (`seg_al_eq`, `seg_Ico_dpt`); when `b_{l+1} + K` is at most the number of
  units this is a complete segment and `seg_info_ge` applies.  Otherwise no later segment is
  selected, since a selected segment `l'` has `b_{l'+1} <` the number of units.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Thm2_2

open Finset Process SlopeTree TreeInput

/-! ## Segment boundaries -/

theorem seg_bU_mono (o K : ℕ) : Monotone (bU o K) := monotone_nat_of_le_succ (bU_mono o K)

theorem seg_bU_succ_succ (o K l : ℕ) : bU o K (l + 1 + 1) = bU o K (l + 1) + K := by
  rw [bU_succ, bU_succ]; ring

section Proc

variable {M : TreeModel} {σ : SegPar} (π : Proc M.N M.Φ (ℕ × ℤ))

/-- A selected segment ends before the last unit of the path. -/
theorem seg_bU_lt_nU (hI : π.toInput = treeInput M σ) {l : ℕ} {g : M.Φ} (h : π.selected l g) :
    bU σ.o σ.K (l + 1) < (pth M σ g).nU :=
  ((sel_iff_A π hI l g).1 h).2.2.1

/-! ## The number of selected segments -/

/-- No segment `l ≥ n` is selected once the path ends before unit `b_n`. -/
theorem seg_not_selected (hI : π.toInput = treeInput M σ) {n l : ℕ} {g : M.Φ}
    (hn : (pth M σ g).nU ≤ bU σ.o σ.K n) (hl : n ≤ l) : ¬ π.selected l g := by
  intro h
  have h1 := seg_bU_lt_nU π hI h
  have h2 : bU σ.o σ.K n ≤ bU σ.o σ.K (l + 1) := seg_bU_mono σ.o σ.K (by omega)
  omega

/-- Pathwise: the number of selected segments among the first `n` is at least `M.nsel` minus one,
once the path ends before unit `b_n`. -/
theorem seg_sum_sel_ge (hI : π.toInput = treeInput M σ) (hK : 0 < σ.K) (n : ℕ) (g : M.Φ)
    (hn : (pth M σ g).nU ≤ bU σ.o σ.K n) :
    M.nsel σ.lam0 σ.lam σ.α σ.γ σ.r0 σ.K σ.Q σ.B σ.g1 σ.e σ.e' σ.o g - 1 ≤
      ∑ l ∈ range n, (if π.selected l g then (1 : ℝ) else 0) := by
  have h1 := sum_sel_ge π hI hK (n + (pth M σ g).nU) g (by omega)
  have h2 : ∑ l ∈ range (n + (pth M σ g).nU), (if π.selected l g then (1 : ℝ) else 0) =
      ∑ l ∈ range n, (if π.selected l g then (1 : ℝ) else 0) +
        ∑ x ∈ range (pth M σ g).nU, (if π.selected (n + x) g then (1 : ℝ) else 0) :=
    Finset.sum_range_add _ _ _
  have h3 : ∑ x ∈ range (pth M σ g).nU, (if π.selected (n + x) g then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun x _ => by simp [seg_not_selected π hI hn (Nat.le_add_right n x)]
  linarith

/-! ## The angle information of a segment -/

/-- Two flags have the same end cell after `k` segments iff they have the same slope cell at its
depth. -/
theorem seg_cF_eq_iff (k : ℕ) (g g' : M.Φ) :
    cF M σ k g' = cF M σ k g ↔ M.T.key (dpt M σ k g) g' = M.T.key (dpt M σ k g) g := by
  constructor
  · intro h
    have h1 : dpt M σ k g' = dpt M σ k g := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [cF] at h2
    rw [h1] at h2
    exact h2
  · intro h
    have h1 : dpt M σ k g' = dpt M σ k g := dpt_congr (σ := σ) (l := k) h le_rfl
    simp only [cF, h1, h]

/-- The mass of the angle atom after `k` segments is the mass of the slope cell at depth `dpt`. -/
theorem seg_angAm (hI : π.toInput = treeInput M σ) (k : ℕ) (g : M.Φ) :
    π.model.angF.am k g = M.T.cm (dpt M σ k g) g := by
  have hμ := mu_A π hI
  have hc := cell_A π hI
  unfold Rectangles.Filt.am Rectangles.atomMass Rectangles.massOf
  unfold Segments.FlagTree.cm Segments.FlagTree.cmP Segments.FlagTree.mass Segments.FlagTree.cellP
  refine Finset.sum_congr ?_ (fun g' _ => hμ g')
  ext g'
  simp only [mem_filter, mem_univ, true_and, Segments.FlagTree.triv]
  show π.cell k (π.S g') = π.cell k (π.S g) ↔
    M.T.key (dpt M σ k g) g' = M.T.key (dpt M σ k g) g
  rw [hc, hc]
  exact seg_cF_eq_iff k g g'

/-- **The angle information of segment `k`** is the actual information of the positions
`[dpt_k, dpt_{k+1})`. -/
theorem seg_al_eq (hI : π.toInput = treeInput M σ) (k : ℕ) (g : M.Φ) :
    π.model.al k g = ∑ i ∈ Ico (dpt M σ k g) (dpt M σ (k + 1) g), M.T.J i g := by
  have hpos : 0 < π.model.angF.μ g := by
    show 0 < π.μ g
    rw [mu_A π hI]; exact M.T.μ_pos g
  show π.model.angF.info k g = _
  rw [Rectangles.Filt.info_eq _ k hpos, seg_angAm π hI k g, seg_angAm π hI (k + 1) g]
  have hab := dpt_mono (σ := σ) k g
  have h1 : ∑ i ∈ range (dpt M σ k g), M.T.J i g =
      Real.logb 2 (M.T.cm 0 g) - Real.logb 2 (M.T.cm (dpt M σ k g) g) :=
    M.T.sum_infoP Segments.FlagTree.triv _ g
  have h2 : ∑ i ∈ range (dpt M σ (k + 1) g), M.T.J i g =
      Real.logb 2 (M.T.cm 0 g) - Real.logb 2 (M.T.cm (dpt M σ (k + 1) g) g) :=
    M.T.sum_infoP Segments.FlagTree.triv _ g
  have h3 : ∑ i ∈ range (dpt M σ k g), M.T.J i g +
      ∑ i ∈ Ico (dpt M σ k g) (dpt M σ (k + 1) g), M.T.J i g =
        ∑ i ∈ range (dpt M σ (k + 1) g), M.T.J i g :=
    Finset.sum_range_add_sum_Ico _ hab
  linarith

/-- The positions between the end cells after `l + 1` and `l + 2` segments are those of the
§4.3 segment of units `[b_{l+1}, b_{l+1} + K)`. -/
theorem seg_Ico_dpt (l : ℕ) (g : M.Φ) :
    Ico (dpt M σ (l + 1) g) (dpt M σ (l + 1 + 1) g) =
      (range (M.stop g)).filter ((pth M σ g).InSeg σ.K (bU σ.o σ.K (l + 1) + σ.K)) := by
  have hle := dpt_le_stop (σ := σ) (l + 1 + 1) g
  have hb := seg_bU_succ_succ σ.o σ.K l
  ext i
  rw [mem_Ico, mem_filter, mem_range]
  unfold Segments.PathData.InSeg
  constructor
  · rintro ⟨h1, h2⟩
    have hi : i < M.stop g := by omega
    have a1 := (dpt_le_iff (σ := σ) (l := l + 1) hi).1 h1
    have a2 : ¬ bU σ.o σ.K (l + 1 + 1) ≤ Segments.U (pth M σ g).st i := fun h => by
      have := (dpt_le_iff (σ := σ) (l := l + 1 + 1) hi).2 h
      omega
    exact ⟨hi, by omega, by omega⟩
  · rintro ⟨hi, h1, h2⟩
    refine ⟨(dpt_le_iff (σ := σ) (l := l + 1) hi).2 (by omega), ?_⟩
    by_contra h
    have := (dpt_le_iff (σ := σ) (l := l + 1 + 1) hi).1 (not_lt.1 h)
    omega

/-- **The segment after segment `l` is complete** (angle information `≥ ⌊K/2⌋ c_t`,
`Segments.FlagTree.seg_info_ge`) when unit `b_{l+2}` is at most the number of units. -/
theorem seg_al_succ_ge (hI : π.toInput = treeInput M σ) {l : ℕ} {g : M.Φ}
    (hj : bU σ.o σ.K (l + 1 + 1) ≤ (pth M σ g).nU) :
    ((σ.K / 2 : ℕ) : ℝ) * min 1 (-Real.logb 2 (1 - σ.lam0)) ≤ π.model.al (l + 1) g := by
  rw [seg_al_eq π hI (l + 1) g, seg_Ico_dpt l g]
  have hb := seg_bU_succ_succ σ.o σ.K l
  have hj' : bU σ.o σ.K (l + 1) + σ.K ≤ (pth M σ g).nU := by omega
  exact M.seg_info_ge (lam0 := σ.lam0) (lam := σ.lam) (α := σ.α) (γ := σ.γ) (r := σ.r0) g σ.K
    (bU σ.o σ.K (l + 1) + σ.K) (Nat.le_add_left _ _) hj'

end Proc

/-! ## The two statements -/

/-- **`SelCountStmt`**: the expected number of selected segments among the first `n` is at least
`E[M.nsel] - 1` once every path ends before unit `b_n`. -/
theorem selCount_holds : SelCountStmt := by
  intro M σ π hI hK n hn
  have hμ : ∀ g, π.μ g = M.T.μ g := mu_A π hI
  have hsum : ∑ g, M.T.μ g = 1 := M.T.μ_sum
  have e : M.T.E (M.nsel σ.lam0 σ.lam σ.α σ.γ σ.r0 σ.K σ.Q σ.B σ.g1 σ.e σ.e' σ.o) - 1 =
      ∑ g, M.T.μ g * (M.nsel σ.lam0 σ.lam σ.α σ.γ σ.r0 σ.K σ.Q σ.B σ.g1 σ.e σ.e' σ.o g - 1) := by
    unfold Segments.FlagTree.E
    simp only [mul_sub, mul_one, sum_sub_distrib, hsum]
  show _ ≤ ∑ g, π.μ g * ∑ l ∈ range n, (if π.selected l g then (1 : ℝ) else 0)
  rw [e]
  refine sum_le_sum fun g _ => ?_
  rw [hμ g]
  exact mul_le_mul_of_nonneg_left (seg_sum_sel_ge π hI hK n g (hn g)) (M.T.μ_pos g).le

/-- **`ShortStmt`**: at most one selected segment of a path is followed by a segment of angle
information `< ⌊K/2⌋ c_t`. -/
theorem short_holds : ShortStmt := by
  intro M σ π hI hK n g
  have key : ∀ a b : ℕ, a < b →
      π.model.al (a + 1) g < ((σ.K / 2 : ℕ) : ℝ) * min 1 (-Real.logb 2 (1 - σ.lam0)) →
      π.selected b g → False := by
    intro a b hab ha hb
    have h1 : (pth M σ g).nU < bU σ.o σ.K (a + 1 + 1) := by
      by_contra h
      have := seg_al_succ_ge π hI (l := a) (not_lt.1 h)
      linarith
    have h2 := seg_bU_lt_nU π hI hb
    have h3 : bU σ.o σ.K (a + 1 + 1) ≤ bU σ.o σ.K (b + 1) := seg_bU_mono σ.o σ.K (by omega)
    omega
  rw [Finset.sum_boole]
  have hcard : ((range n).filter (fun l => π.selected l g ∧ π.model.al (l + 1) g <
      ((σ.K / 2 : ℕ) : ℝ) * min 1 (-Real.logb 2 (1 - σ.lam0)))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a b h ha.2.2 hb.2.1
    · exact key b a h hb.2.2 ha.2.1
  exact_mod_cast hcard

end Thm2_2
end Halving
