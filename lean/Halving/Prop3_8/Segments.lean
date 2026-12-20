module

public import Halving.Prop3_8.Hyp

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Prop3_8

open Finset Process SlopeTree TreeInput

section Proc

variable {M : TreeModel} {σ : SegPar} (π : Proc M.N M.Φ (ℕ × ℤ))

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

theorem seg_al_succ_ge (hI : π.toInput = treeInput M σ) {l : ℕ} {g : M.Φ}
    (hlt : dpt M σ (l + 1 + 1) g < M.stop g) :
    -Real.logb 2 (1 - σ.lam0) * σ.K ≤ π.model.al (l + 1) g := by
  have h12 := dpt_mono (σ := σ) (l + 1) g
  have e1 := (dpt_maj (σ := σ) (l := l + 1) (g := g) (by rw [bM_succ]; omega) (by omega)).2
  have e2 := (dpt_maj (σ := σ) (l := l + 1 + 1) (by rw [bM_succ]; omega) hlt).2
  rw [bM_succ_succ] at e2
  have h := (pth M σ g).sum_Ico_ge (c0 := -Real.logb 2 (1 - σ.lam0))
    (fun i => M.T.infoP_nonneg _ i g) (fun i hi => M.T.J_ge_of_sb hi) h12
  rw [show (pth M σ g).mc (dpt M σ (l + 1 + 1) g) - (pth M σ g).mc (dpt M σ (l + 1) g) = σ.K
    by omega] at h
  rw [seg_al_eq π hI (l + 1) g]
  exact h
end Proc

theorem nextSeg_holds : NextSegStmt := by
  intro M σ π hI n g
  have key : ∀ a b : ℕ, a < b →
      π.model.al (a + 1) g < -Real.logb 2 (1 - σ.lam0) * σ.K → π.selected b g → False := by
    intro a b hab ha hb
    have h1 : M.stop g ≤ dpt M σ (a + 1 + 1) g := by
      by_contra h
      have := seg_al_succ_ge π hI (l := a) (not_le.1 h)
      linarith
    have h2 : dpt M σ (b + 1) g < M.stop g := ((sel_iff_A π hI b g).1 hb).2.1
    have h3 := dpt_mono' (σ := σ) (show a + 1 + 1 ≤ b + 1 by omega) g
    omega
  rw [Finset.sum_boole]
  have hcard : ((range n).filter (fun l => π.selected l g ∧ π.model.al (l + 1) g <
      -Real.logb 2 (1 - σ.lam0) * σ.K)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a b h ha.2.2 hb.2.1
    · exact key b a h hb.2.2 ha.2.1
  exact_mod_cast hcard

end Prop3_8
end Halving
