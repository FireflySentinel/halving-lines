import Halving.Prop6_2.Prop3_1Concl
import Halving.Process.TreeInputLink

/-!
# Proposition 6.2: the hypotheses of §3 at the start of the segments, from the tree model

For a process `π` on the input `TreeInput.treeInput M σ` of a tree model `M`, with `1 ≤ π.A` and
`σ.o < σ.K`, the hypotheses of §3 (`Prop3_1.Hyp`) hold on the atom of every history after `l`
segments (`Hy_A`), through `Hy_of`:
* `stop`: the end depth `dpt (l+1)` of the segment is determined by the slope cell at any depth
  beyond it (`TreeInput.dpt_congr`), and the cells of relative depth `i` of the normalised slope are the
  keys of depth `dpt l + i` (`dcell_sN_key`);
* `major_lt`: a major cell has a flag of the atom for which it is not terminal, hence (`stop`) it is
  not terminal for any flag in it;
* `major_K`: a major position is a unit start (`Segments.isStart_of_maj`), the positions of segment
  `l+1` lie in the units `[b_l, b_{l+1})` (`TreeInput.dpt_le_iff`), and `b_{l+1} - b_l ≤ K`
  (`b_1 - b_0 = o + 1`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Prop6_2

open Finset Process HorizInfo

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-! ## The normalised slope cells are keys of the flag tree -/

/-- With the dyadic angle cells (`HorizInfo.Link`), the cell of relative depth `i` of the normalised slope
of segment `l+1` is the key of depth `d₀ + i` minus `2^i` times the key of the start cell. -/
theorem dcell_sN_key {π : Proc N Φ C} {T : Segments.FlagTree Φ} {θs : ℝ} {dep : C → ℕ}
    {ky : C → ℤ} (hL : Link π T θs dep ky) (l : ℕ) (g g' : Φ) (i : ℕ) :
    Covariance.dcell i (sN π l g g') = T.key (dep (c0 π l g) + i) g' - 2 ^ i * ky (c0 π l g) := by
  rw [hL.key_eq, ← Int.floor_sub_intCast]
  unfold Covariance.dcell sN
  rw [hL.sc_eq, hL.wc_eq]
  congr 1
  push_cast
  rw [pow_add]
  field_simp
  ring

/-! ## The segments of the tree model -/

/-- The units of one segment: `b_{l+1} - b_l ≤ K` when `o < K`. -/
theorem bU_succ_sub_le {o K : ℕ} (hoK : o < K) (l : ℕ) :
    TreeInput.bU o K (l + 1) - TreeInput.bU o K l ≤ K := by
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h
    rw [TreeInput.bU_succ, TreeInput.bU_zero]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [TreeInput.bU_succ, TreeInput.bU_succ]
    have : (m + 1) * K = m * K + K := by ring
    omega

section Model

variable {M : SlopeTree.TreeModel} {σ : TreeInput.SegPar} {π : Proc M.N M.Φ (ℕ × ℤ)}

theorem c0_A (hI : π.toInput = TreeInput.treeInput M σ) (l : ℕ) (g : M.Φ) :
    c0 π l g = TreeInput.cF M σ l g := by
  unfold c0
  rw [Proc.hist_fst]
  exact TreeInput.cell_A π hI l g

theorem cOf_A (hI : π.toInput = TreeInput.treeInput M σ) (l : ℕ) (g : M.Φ) :
    π.cOf l g = TreeInput.cF M σ (l + 1) g :=
  TreeInput.cell_A π hI (l + 1) g

theorem d0_A (hI : π.toInput = TreeInput.treeInput M σ) (l : ℕ) (g : M.Φ) :
    d0 π l g Prod.fst = TreeInput.dpt M σ l g := by
  unfold d0
  rw [c0_A hI]
  rfl

theorem nE_A (hI : π.toInput = TreeInput.treeInput M σ) (l : ℕ) (g : M.Φ) :
    nE π l g Prod.fst = TreeInput.dpt M σ (l + 1) g - TreeInput.dpt M σ l g := by
  unfold nE
  rw [cOf_A hI, c0_A hI]
  rfl

/-- On the atom of a history the start depth is constant. -/
theorem dpt_hist (hI : π.toInput = TreeInput.treeInput M σ) {l : ℕ} {g₀ f : M.Φ}
    (e : π.hist l f = π.hist l g₀) : TreeInput.dpt M σ l f = TreeInput.dpt M σ l g₀ := by
  have h : c0 π l f = c0 π l g₀ := by unfold c0; rw [e]
  rw [c0_A hI, c0_A hI] at h
  exact congrArg Prod.fst h

/-- On the atom of the history of `g₀`, the slope cells of relative depth `i` are the keys of depth
`dpt l g₀ + i`. -/
theorem dcell_sN_A (hI : π.toInput = TreeInput.treeInput M σ) {l : ℕ} {g₀ f : M.Φ}
    (e : π.hist l f = π.hist l g₀) (i : ℕ) :
    Covariance.dcell i (sN π l f f) =
      M.T.key (TreeInput.dpt M σ l g₀ + i) f - 2 ^ i * (TreeInput.cF M σ l g₀).2 := by
  rw [sN_hist e, dcell_sN_key (TreeInput.link_A π hI) l g₀ f i, c0_A hI l g₀]
  rfl

theorem dcell_sN_eq_iff (hI : π.toInput = TreeInput.treeInput M σ) {l : ℕ} {g₀ f f' : M.Φ}
    (e : π.hist l f = π.hist l g₀) (e' : π.hist l f' = π.hist l g₀) (i : ℕ) :
    Covariance.dcell i (sN π l f f) = Covariance.dcell i (sN π l f' f') ↔
      M.T.key (TreeInput.dpt M σ l g₀ + i) f = M.T.key (TreeInput.dpt M σ l g₀ + i) f' := by
  rw [dcell_sN_A hI e, dcell_sN_A hI e']
  exact sub_left_inj

/-- The boundary depth is a stopping time: flags with the same key at depth `D` are both before or
both not before it. -/
theorem lt_dpt_iff {l D : ℕ} {f f' : M.Φ} (h : M.T.key D f = M.T.key D f') :
    D < TreeInput.dpt M σ l f ↔ D < TreeInput.dpt M σ l f' := by
  constructor
  · intro h1
    by_contra h2
    have := TreeInput.dpt_congr (σ := σ) (l := l) (g := f') (g' := f) h (not_lt.1 h2)
    omega
  · intro h1
    by_contra h2
    have := TreeInput.dpt_congr (σ := σ) (l := l) (g := f) (g' := f') h.symm (not_lt.1 h2)
    omega

/-! ## The hypotheses of §3 on every atom -/

/-- **The hypotheses of §3 at the start of every segment** for a process on the input of a tree
model: on the atom of the history `π.hist l g`, with the normalised coordinates, the stopping depth
`nE` and the major positions of the tree model (`sdOf π l M.T Prod.fst σ.lam0`), `Prop3_1.Hyp` holds with
`K = σ.K`. -/
theorem Hy_A (hI : π.toInput = TreeInput.treeInput M σ) (hA : 1 ≤ π.A) (hoK : σ.o < σ.K) :
    ∀ l g, (sdOf π l M.T Prod.fst σ.lam0).Hy (π.hist l g) σ.K := by
  intro l g
  have hstop : ∀ f f' : (sdOf π l M.T Prod.fst σ.lam0).Om (π.hist l g), ∀ i,
      Covariance.dcell i (sN π l f.1 f.1) = Covariance.dcell i (sN π l f'.1 f'.1) →
        (i < nE π l f.1 Prod.fst ↔ i < nE π l f'.1 Prod.fst) := by
    intro f f' i hc
    have e : π.hist l f.1 = π.hist l g := f.2
    have e' : π.hist l f'.1 = π.hist l g := f'.2
    have hk := (dcell_sN_eq_iff hI e e' i).1 hc
    have h1 := lt_dpt_iff (σ := σ) (l := l + 1) hk
    rw [nE_A hI, nE_A hI, dpt_hist hI e, dpt_hist hI e']
    constructor
    · intro h
      have := h1.1 (by omega)
      omega
    · intro h
      have := h1.2 (by omega)
      omega
  -- a major cell of the atom met by `f` at relative depth `i`
  have hmaj' : ∀ (f : (sdOf π l M.T Prod.fst σ.lam0).Om (π.hist l g)) (i : ℕ),
      (sdOf π l M.T Prod.fst σ.lam0).major (π.hist l g) i (Covariance.dcell i (sN π l f.1 f.1)) →
        i < nE π l f.1 Prod.fst ∧ σ.lam0 ≤ M.T.sb (TreeInput.dpt M σ l g + i) f.1 := by
    intro f i hmj
    have e : π.hist l f.1 = π.hist l g := f.2
    have hmj' : ∃ f' : (sdOf π l M.T Prod.fst σ.lam0).Om (π.hist l g),
        Covariance.dcell i (sN π l f'.1 f'.1) = Covariance.dcell i (sN π l f.1 f.1) ∧
          (i < nE π l f'.1 Prod.fst ∧ σ.lam0 ≤ M.T.sb (d0 π l f'.1 Prod.fst + i) f'.1) := hmj
    obtain ⟨f', hc, hn, hsb⟩ := hmj'
    have e' : π.hist l f'.1 = π.hist l g := f'.2
    refine ⟨(hstop f' f i hc).1 hn, ?_⟩
    have hk := (dcell_sN_eq_iff hI e' e i).1 hc
    rw [d0_A hI, dpt_hist hI e'] at hsb
    exact le_of_le_of_eq hsb (M.T.sb_congr hk)
  refine Hy_of (TreeInput.hyp_A π hI hA) l M.T Prod.fst σ.lam0 σ.K g hstop
    (fun f i hmj => (hmaj' f i hmj).1) ?_
  intro f
  have e : π.hist l f.1 = π.hist l g := f.2
  have hD : TreeInput.dpt M σ l f.1 = TreeInput.dpt M σ l g := dpt_hist hI e
  -- the positions of the filter are major positions of `f` inside segment `l+1`
  have hpos : ∀ i, i < nE π l f.1 Prod.fst →
      (sdOf π l M.T Prod.fst σ.lam0).major (π.hist l g) i (Covariance.dcell i (sN π l f.1 f.1)) →
        TreeInput.dpt M σ l g + i < TreeInput.dpt M σ (l + 1) f.1 ∧
          (TreeInput.pth M σ f.1).st (TreeInput.dpt M σ l g + i) := by
    intro i hi hmj
    have h2 := (hmaj' f i hmj).2
    rw [nE_A hI, hD] at hi
    exact ⟨by omega, Segments.isStart_of_maj (fun j => M.T.J j f.1)
      (fun j => σ.lam0 ≤ M.T.sb j f.1) h2⟩
  refine le_trans (Finset.card_le_card_of_injOn
    (t := Ico (TreeInput.bU σ.o σ.K l) (TreeInput.bU σ.o σ.K (l + 1)))
    (fun i => Segments.U (TreeInput.pth M σ f.1).st (TreeInput.dpt M σ l g + i)) ?_ ?_) ?_
  · intro i hi
    obtain ⟨hi1, hi2⟩ := mem_filter.1 (Finset.mem_coe.1 hi)
    obtain ⟨h1, -⟩ := hpos i (mem_range.1 hi1) hi2
    have hs : TreeInput.dpt M σ l g + i < M.stop f.1 :=
      lt_of_lt_of_le h1 (TreeInput.dpt_le_stop (σ := σ) (l + 1) f.1)
    rw [Finset.mem_coe, mem_Ico]
    constructor
    · exact (TreeInput.dpt_le_iff (σ := σ) (l := l) hs).1 (by omega)
    · by_contra hc
      have := (TreeInput.dpt_le_iff (σ := σ) (l := l + 1) hs).2 (not_lt.1 hc)
      omega
  · intro i hi i' hi' he
    obtain ⟨hi1, hi2⟩ := mem_filter.1 (Finset.mem_coe.1 hi)
    obtain ⟨hi1', hi2'⟩ := mem_filter.1 (Finset.mem_coe.1 hi')
    have hs := (hpos i (mem_range.1 hi1) hi2).2
    have hs' := (hpos i' (mem_range.1 hi1') hi2').2
    have he' : Segments.U (TreeInput.pth M σ f.1).st (TreeInput.dpt M σ l g + i) =
        Segments.U (TreeInput.pth M σ f.1).st (TreeInput.dpt M σ l g + i') := he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := Segments.U_lt_of_start _ (TreeInput.st0 M σ f.1)
        (show TreeInput.dpt M σ l g + i < TreeInput.dpt M σ l g + i' by omega) hs'
      omega
    · have := Segments.U_lt_of_start _ (TreeInput.st0 M σ f.1)
        (show TreeInput.dpt M σ l g + i' < TreeInput.dpt M σ l g + i by omega) hs
      omega
  · rw [Nat.card_Ico]
    exact bU_succ_sub_le hoK l

end Model

end Prop6_2
end Halving
