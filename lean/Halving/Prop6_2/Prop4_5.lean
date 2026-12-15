import Halving.Prop6_2.Prop3_1Concl
import Halving.Prop6_2.Prop4_5Cover
import Halving.Process.TreeInputLink

/-!
# Proposition 4.5 at the start of the segments, on the input of a tree model

For a process `π` on the input `TreeInput.treeInput M σ` of a tree model `M` and a selected segment
`l+1` of the flag `g`, the three facts that Proposition 3.1 uses on the atom of the history
`h = π.hist l g` (law `σ` given `h`, normalised slope `sN`, relative depth `n = nE`), with
`Λ₀ = lam0Cov C_λ ε Q` and `a_l = aSeg`:

* at least `g K` good positions (`Prop3_1.Gset`), for `g ≤ g₁`;
* `0 ≤ a_l ≤ Λ₀ K`;
* the covering condition (3.4) with `a_* = a_l` (`Prop3_1.Cover`).

They are `prop4_5_A45`, in the form of the hypothesis `h45` of `prop31At_of` (`h45_A45`).

The positions of segment `l+1` are the absolute depths `[dpt l g, dpt (l+1) g)`, i.e. the positions
of the §4.3 segment of units `[b_l, b_{l+1})` (`seg_eq_A45`); relative position `p` is absolute
depth `dpt l g + p`.  The relative slope cells are the keys of the flag tree shifted by the start
cell (`scell_A45`), and a flag with the point of `g` and the slope cell of `g` at a depth below the
start of the segment has the history of `g` (`hist_eq_A45`): the history is a function of the point
and the earlier angle cells.  So under `σ` the conditional masses given the point and a slope cell
are those of the flag tree divided by the mass of the atom (`mass_atom_A45`), a good position of
the tree model (`M.good`, `Segments.FlagTree.GoodAt`) at absolute depth `dpt l g + p` is a good position `p` of §3
(`good_A45`), and Proposition 4.5 for the path (`prop4_5_cover`) gives the three facts.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Prop6_2

open Finset Process HorizInfo TreeInput SlopeTree

/-! ## Two facts for any process -/

section General

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-- With the dyadic angle cells of `Link`, the relative dyadic cells of the normalised slope are
the keys of `T` shifted by the start cell. -/
theorem dcell_sN_link {π : Proc N Φ C} {T : Segments.FlagTree Φ} {θs : ℝ} {dep : C → ℕ}
    {ky : C → ℤ} (hL : Link π T θs dep ky) (l : ℕ) (g y : Φ) (t : ℕ) :
    Covariance.dcell t (sN π l g y) = T.key (d0 π l g dep + t) y - 2 ^ t * ky (c0 π l g) := by
  unfold Covariance.dcell sN d0
  rw [hL.key_eq _ y, hL.sc_eq, hL.wc_eq]
  have e : (2 : ℝ) ^ t * ((π.S y - (θs + 2 * (ky (c0 π l g) : ℝ) / 2 ^ dep (c0 π l g))) /
      (2 / 2 ^ dep (c0 π l g))) =
      (π.S y - θs) / 2 * 2 ^ (dep (c0 π l g) + t) - (((2 : ℤ) ^ t * ky (c0 π l g) : ℤ) : ℝ) := by
    push_cast
    rw [pow_add]
    field_simp
    ring
  rw [e, Int.floor_sub_intCast]

/-- **The mass under `σ` of a set of flags of the atom** is its mass divided by the mass of the
atom. -/
theorem mass_atom_A45 (π : Proc N Φ C) (l : ℕ) (T : Segments.FlagTree Φ) (dep : C → ℕ) (lam0 : ℝ)
    (g : Φ) (s : Finset Φ) (hs : ∀ x ∈ s, π.hist l x = π.hist l g) :
    Covariance.mass ((sdOf π l T dep lam0).σ (π.hist l g)) {f | f.1 ∈ s} =
      (∑ x ∈ s, π.μ x) / hm π l g := by
  have key : ∀ f : (sdOf π l T dep lam0).Om (π.hist l g),
      {f : (sdOf π l T dep lam0).Om (π.hist l g) | f.1 ∈ s}.indicator
        ((sdOf π l T dep lam0).σ (π.hist l g)) f =
        if f.1 ∈ s then π.μ f.1 / hm π l g else 0 := by
    intro f
    by_cases hf : f.1 ∈ s
    · rw [Set.indicator_of_mem
        (show f ∈ {f : (sdOf π l T dep lam0).Om (π.hist l g) | f.1 ∈ s} from hf), if_pos hf]
      show π.μ f.1 / (sdOf π l T dep lam0).hm (π.hist l g) = π.μ f.1 / hm π l g
      rw [hm_sdOf]
    · rw [Set.indicator_of_notMem
        (show f ∉ {f : (sdOf π l T dep lam0).Om (π.hist l g) | f.1 ∈ s} from hf), if_neg hf]
  have e2 : ∑ x ∈ univ.filter (fun x => π.hist l x = π.hist l g),
      (if x ∈ s then π.μ x / hm π l g else 0) =
      ∑ f : (sdOf π l T dep lam0).Om (π.hist l g), (if f.1 ∈ s then π.μ f.1 / hm π l g else 0) :=
    Finset.sum_subtype (univ.filter (fun x => π.hist l x = π.hist l g))
      (fun x => by simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl)
      (fun x => if x ∈ s then π.μ x / hm π l g else 0)
  have hne : ∀ x ∈ (univ : Finset Φ), (if x ∈ s then π.μ x / hm π l g else 0) ≠ 0 →
      π.hist l x = π.hist l g := by
    intro x _ hx
    by_contra hc
    exact hx (if_neg (fun hxs => hc (hs x hxs)))
  unfold Covariance.mass
  rw [sum_congr rfl fun f _ => key f, ← e2, Finset.sum_filter_of_ne hne, Fintype.sum_ite_mem,
    sum_div]

end General

/-! ## The segments of the process on the input of a tree model -/

section A

variable {M : TreeModel} {σ : SegPar}

theorem cF_fst_A45 (l : ℕ) (g : M.Φ) : (cF M σ l g).1 = dpt M σ l g := rfl

theorem c0_A45 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    c0 π l g = cF M σ l g := by
  unfold c0
  rw [Proc.hist_fst]
  exact cell_A π hI l g

theorem cOf_A45 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    π.cOf l g = cF M σ (l + 1) g := by
  unfold Proc.cOf
  exact cell_A π hI (l + 1) g

/-- The start of segment `l+1` is the absolute depth `dpt l g`. -/
theorem d0_A45 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    d0 π l g Prod.fst = dpt M σ l g := by
  unfold d0
  rw [c0_A45 π hI, cF_fst_A45]

/-- The relative depth of the end cell of segment `l+1`. -/
theorem nE_A45 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    nE π l g Prod.fst = dpt M σ (l + 1) g - dpt M σ l g := by
  unfold nE
  rw [cOf_A45 π hI, c0_A45 π hI, cF_fst_A45, cF_fst_A45]

theorem end_A45 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    d0 π l g Prod.fst + nE π l g Prod.fst = dpt M σ (l + 1) g := by
  rw [d0_A45 π hI, nE_A45 π hI]
  have := dpt_mono (σ := σ) l g
  omega

/-- **The history is a function of the point and the earlier angle cells**: a flag with the point
of `g` and the slope cell of `g` at a depth `D` at least the start of segment `l+1` has the
history of `g` after `l` segments. -/
theorem hist_eq_A45 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) {l D : ℕ}
    {g g' : M.Φ} (hD : dpt M σ l g ≤ D) (hP : π.P g' = π.P g)
    (hk : M.T.key D g' = M.T.key D g) : π.hist l g' = π.hist l g := by
  have hk0 : M.T.key (dpt M σ l g) g' = M.T.key (dpt M σ l g) g := M.T.key_eq_of_le hD hk
  have hd : dpt M σ l g' = dpt M σ l g := dpt_congr hk hD
  have hc : cF M σ l g' = cF M σ l g := by
    show (dpt M σ l g', M.T.key (dpt M σ l g') g') = (dpt M σ l g, M.T.key (dpt M σ l g) g)
    rw [hd, hk0]
  have hcell : π.cell l (π.S g') = π.cell l (π.S g) := by
    rw [cell_A π hI, cell_A π hI, hc]
  refine Prod.ext ?_ ?_
  · rw [Proc.hist_fst, Proc.hist_fst]
    exact hcell
  · rw [Proc.hist_snd, Proc.hist_snd, hP, hcell]

/-- The relative dyadic cells of the normalised slope are the keys of `M.T` at the absolute depths,
shifted by the start cell. -/
theorem dcell_sN_A45 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ)
    (g y : M.Φ) (t : ℕ) :
    Covariance.dcell t (sN π l g y) = M.T.key (dpt M σ l g + t) y - 2 ^ t * (cF M σ l g).2 := by
  rw [dcell_sN_link (link_A π hI), d0_A45 π hI, c0_A45 π hI]

/-- The slope cells `S_t` of §3 on the atom of `h = π.hist l g`. -/
theorem scell_A45 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ)
    (f : (sdOf π l M.T Prod.fst σ.lam0).Om (π.hist l g)) (t : ℕ) :
    Prop3_1.scell ((sdOf π l M.T Prod.fst σ.lam0).Sf (π.hist l g)) t f =
      M.T.key (dpt M σ l g + t) f.1 - 2 ^ t * (cF M σ l g).2 := by
  have e : π.hist l f.1 = π.hist l g := f.2
  show Covariance.dcell t (sN π l f.1 f.1) = _
  rw [sN_hist e, dcell_sN_A45 π hI]

/-! ### The positions of a segment -/

/-- Below the stopping level, position `p` lies in the §4.3 segment of units `[b_l, b_{l+1})`
iff `dpt l g ≤ p < dpt (l+1) g`. -/
theorem inSeg_iff_A45 {l : ℕ} (hl : 1 ≤ l) {g : M.Φ} {p : ℕ} (hp : p < M.stop g) :
    (pth M σ g).InSeg σ.K (TreeInput.bU σ.o σ.K (l + 1)) p ↔
      dpt M σ l g ≤ p ∧ p < dpt M σ (l + 1) g := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have h1 := dpt_le_iff (σ := σ) (l := m + 1) hp
  have h2 := dpt_le_iff (σ := σ) (l := m + 1 + 1) hp
  rw [TreeInput.bU_succ] at h1 h2
  rw [← not_le, h1, h2]
  unfold Segments.PathData.InSeg
  rw [TreeInput.bU_succ]
  have e : (m + 1) * σ.K = m * σ.K + σ.K := by ring
  rw [e]
  generalize m * σ.K = a
  generalize Segments.U (pth M σ g).st p = u
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h3, h4⟩
    exact ⟨by omega, by omega⟩

/-- **The positions of segment `l+1`** are the absolute depths `[dpt l g, dpt (l+1) g)`. -/
theorem seg_eq_A45 {l : ℕ} (hl : 1 ≤ l) (g : M.Φ) :
    (range (pth M σ g).n).filter ((pth M σ g).InSeg σ.K (TreeInput.bU σ.o σ.K (l + 1))) =
      Ico (dpt M σ l g) (dpt M σ (l + 1) g) := by
  have hs := dpt_le_stop (σ := σ) (l + 1) g
  ext p
  rw [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨hp, hin⟩
    exact (inSeg_iff_A45 hl (show p < M.stop g from hp)).1 hin
  · rintro ⟨h1, h2⟩
    have hp : p < M.stop g := by omega
    exact ⟨hp, (inSeg_iff_A45 hl hp).2 ⟨h1, h2⟩⟩

/-- **`a_l` is the information of the §4.3 segment** of units `[b_l, b_{l+1})`. -/
theorem aSeg_A45 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) {l : ℕ} (hl : 1 ≤ l)
    (g : M.Φ) :
    aSeg π M.T Prod.fst l g =
      ∑ i ∈ (range (pth M σ g).n).filter ((pth M σ g).InSeg σ.K (TreeInput.bU σ.o σ.K (l + 1))),
        (pth M σ g).J i := by
  rw [seg_eq_A45 hl g]
  unfold aSeg
  rw [end_A45 π hI, d0_A45 π hI]
  try rfl

/-! ### Good positions -/

/-- **Goodness is unchanged under `σ`**: a good position of the tree model at absolute depth
`dpt l g + i` of segment `l+1` is the good position `i` of §3 on the atom of the history of `g`
(the cells `kL, kR` are shifted by the start cell, the conditional masses are divided by the mass of
the atom). -/
theorem good_A45 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) {l : ℕ} {g : M.Φ}
    {i : ℕ} (hi : i < nE π l g Prod.fst)
    (hgood : M.good σ.lam0 σ.α σ.γ σ.r0 (dpt M σ l g + i) g) :
    Prop3_1.good ((sdOf π l M.T Prod.fst σ.lam0).σ (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).Pf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).Sf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).major (π.hist l g))
      σ.α σ.γ σ.r0 i ⟨g, rfl⟩ := by
  have hg' : M.T.GoodAt M.pt σ.lam0 σ.α σ.γ σ.r0 (dpt M σ l g + i) g := hgood
  obtain ⟨hlam, kL, kR, hkL, hkR, hmL, hmR, hsep⟩ := hg'
  have hP : π.P = M.pt := (fields_A π hI).2.2.1
  have hμ : ∀ x, π.μ x = M.T.μ x := (link_A π hI).μ_eq
  have hpos : 0 < hm π l g := by
    rw [← hm_sdOf π l M.T Prod.fst σ.lam0 g]
    exact (sdOf π l M.T Prod.fst σ.lam0).hm_pos π.μ_pos g
  have hσ0 : ∀ f, 0 ≤ (sdOf π l M.T Prod.fst σ.lam0).σ (π.hist l g) f := fun f =>
    div_nonneg (π.μ_pos f.1).le ((sdOf π l M.T Prod.fst σ.lam0).hm_pos π.μ_pos g).le
  have hs0 : ∀ t, Prop3_1.scell ((sdOf π l M.T Prod.fst σ.lam0).Sf (π.hist l g)) t ⟨g, rfl⟩ =
      M.T.key (dpt M σ l g + t) g - 2 ^ t * (cF M σ l g).2 := fun t =>
    scell_A45 π hI l g ⟨g, rfl⟩ t
  have hA : ∀ f' : (sdOf π l M.T Prod.fst σ.lam0).Om (π.hist l g),
      ((sdOf π l M.T Prod.fst σ.lam0).Pf (π.hist l g) f' = (sdOf π l M.T Prod.fst σ.lam0).Pf (π.hist l g) ⟨g, rfl⟩ ↔ M.pt f'.1 = M.pt g) := by
    intro f'
    show π.P f'.1 = π.P g ↔ _
    rw [hP]
  -- the flags of the conditional cell of `g` at depth `dpt l g + i` have the history of `g`
  have hcellH : ∀ x ∈ M.T.cellP M.pt (dpt M σ l g + i) g, π.hist l x = π.hist l g := by
    intro x hx
    rw [Segments.FlagTree.mem_cellP] at hx
    exact hist_eq_A45 π hI (Nat.le_add_right _ _) (by rw [hP]; exact hx.1) hx.2
  have hcoarse : {f' : (sdOf π l M.T Prod.fst σ.lam0).Om (π.hist l g) | (sdOf π l M.T Prod.fst σ.lam0).Pf (π.hist l g) f' = (sdOf π l M.T Prod.fst σ.lam0).Pf (π.hist l g) ⟨g, rfl⟩ ∧
      Prop3_1.scell ((sdOf π l M.T Prod.fst σ.lam0).Sf (π.hist l g)) i f' = Prop3_1.scell ((sdOf π l M.T Prod.fst σ.lam0).Sf (π.hist l g)) i ⟨g, rfl⟩} =
      {f' | f'.1 ∈ M.T.cellP M.pt (dpt M σ l g + i) g} := by
    ext f'
    simp only [Set.mem_setOf_eq, Segments.FlagTree.mem_cellP]
    rw [scell_A45 π hI l g f' i, hs0 i, sub_left_inj, hA f']
  have hmc : Covariance.mass ((sdOf π l M.T Prod.fst σ.lam0).σ (π.hist l g)) {f' | f'.1 ∈ M.T.cellP M.pt (dpt M σ l g + i) g} =
      M.T.cmP M.pt (dpt M σ l g + i) g / hm π l g := by
    rw [mass_atom_A45 π l M.T Prod.fst σ.lam0 g _ hcellH]
    congr 1
    exact sum_congr rfl fun x _ => hμ x
  have hfine_eq : ∀ k : ℤ, Covariance.mass ((sdOf π l M.T Prod.fst σ.lam0).σ (π.hist l g))
      {f' | f'.1 ∈ (M.T.cellP M.pt (dpt M σ l g + i) g).filter
        (fun ω' => M.T.key (dpt M σ l g + i + 1 + σ.r0) ω' = k)} =
      M.T.mass ((M.T.cellP M.pt (dpt M σ l g + i) g).filter
        (fun ω' => M.T.key (dpt M σ l g + i + 1 + σ.r0) ω' = k)) / hm π l g := by
    intro k
    rw [mass_atom_A45 π l M.T Prod.fst σ.lam0 g _ (fun x hx => hcellH x (mem_filter.1 hx).1)]
    congr 1
    exact sum_congr rfl fun x _ => hμ x
  have hfine : ∀ k : ℤ, Covariance.mass ((sdOf π l M.T Prod.fst σ.lam0).σ (π.hist l g))
      {f' | f'.1 ∈ (M.T.cellP M.pt (dpt M σ l g + i) g).filter
        (fun ω' => M.T.key (dpt M σ l g + i + 1 + σ.r0) ω' = k)} ≤
      Covariance.mass ((sdOf π l M.T Prod.fst σ.lam0).σ (π.hist l g))
        {f' | (sdOf π l M.T Prod.fst σ.lam0).Pf (π.hist l g) f' = (sdOf π l M.T Prod.fst σ.lam0).Pf (π.hist l g) ⟨g, rfl⟩ ∧
          Prop3_1.scell ((sdOf π l M.T Prod.fst σ.lam0).Sf (π.hist l g)) (i + 1 + σ.r0) f' =
            k - 2 ^ (i + 1 + σ.r0) * (cF M σ l g).2} := by
    intro k
    refine Covariance.mass_mono hσ0 ?_
    intro f' hf'
    simp only [Set.mem_setOf_eq, mem_filter, Segments.FlagTree.mem_cellP] at hf' ⊢
    rw [hA f', scell_A45 π hI l g f' (i + 1 + σ.r0),
      show dpt M σ l g + (i + 1 + σ.r0) = dpt M σ l g + i + 1 + σ.r0 by omega, hf'.2]
    exact ⟨hf'.1.1, rfl⟩
  have hmaj : (sdOf π l M.T Prod.fst σ.lam0).major (π.hist l g) i (Prop3_1.scell ((sdOf π l M.T Prod.fst σ.lam0).Sf (π.hist l g)) i ⟨g, rfl⟩) := by
    unfold SD.major
    refine ⟨⟨g, rfl⟩, rfl, ?_⟩
    show i < nE π l g Prod.fst ∧ σ.lam0 ≤ M.T.sb (d0 π l g Prod.fst + i) g
    rw [d0_A45 π hI]
    exact ⟨hi, hlam⟩
  unfold Prop3_1.good
  refine ⟨hmaj, kL - 2 ^ (i + 1 + σ.r0) * (cF M σ l g).2,
    kR - 2 ^ (i + 1 + σ.r0) * (cF M σ l g).2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs0 i]
    have e : kL - 2 ^ (i + 1 + σ.r0) * (cF M σ l g).2 =
        kL + -(2 ^ (i + 1) * (cF M σ l g).2) * 2 ^ σ.r0 := by ring
    rw [e, Int.add_mul_ediv_right _ _ (show (2 : ℤ) ^ σ.r0 ≠ 0 by positivity), hkL]
    ring
  · rw [hs0 i]
    have e : kR - 2 ^ (i + 1 + σ.r0) * (cF M σ l g).2 =
        kR + -(2 ^ (i + 1) * (cF M σ l g).2) * 2 ^ σ.r0 := by ring
    rw [e, Int.add_mul_ediv_right _ _ (show (2 : ℤ) ^ σ.r0 ≠ 0 by positivity), hkR]
    ring
  · rw [hcoarse, hmc]
    refine le_trans ?_ (hfine kL)
    rw [hfine_eq kL, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmL hpos.le
  · rw [hcoarse, hmc]
    refine le_trans ?_ (hfine kR)
    rw [hfine_eq kR, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmR hpos.le
  · push_cast
    linarith

/-- A good position of the §4.3 segment `[b_l, b_{l+1})` of the path of `g`, shifted by the start
`dpt l g`, is a good position of §3 on the atom of the history of `g`. -/
theorem mem_Gset_A45 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) {l : ℕ}
    (hl : 1 ≤ l) {g : M.Φ} {p : ℕ} (hpn : p < (pth M σ g).n)
    (hin : (pth M σ g).InSeg σ.K (TreeInput.bU σ.o σ.K (l + 1)) p) (hgood : (pth M σ g).good p) :
    dpt M σ l g ≤ p ∧ p - dpt M σ l g ∈ Prop3_1.Gset ((sdOf π l M.T Prod.fst σ.lam0).σ (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).Pf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).Sf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).nf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).major (π.hist l g)) σ.α σ.γ σ.r0 ⟨g, rfl⟩ := by
  obtain ⟨hd1, hd2⟩ := (inSeg_iff_A45 hl (show p < M.stop g from hpn)).1 hin
  refine ⟨hd1, ?_⟩
  have hi : p - dpt M σ l g < nE π l g Prod.fst := by
    rw [nE_A45 π hI]
    omega
  unfold Prop3_1.Gset
  rw [mem_filter, mem_range]
  refine ⟨hi, good_A45 π hI hi ?_⟩
  rw [show dpt M σ l g + (p - dpt M σ l g) = p by omega]
  exact hgood

/-! ## Proposition 4.5 on the atom -/

/-- **Proposition 4.5 at the start of a selected segment** `l+1` of `g`, for a process on the input
of the tree model, on the atom of the history `h = π.hist l g` (law `σ` given `h`): with
`Λ₀ = lam0Cov C_λ ε Q`, `ν = c_* g/8` (`Prop3_1.nu σ.α gg`), `gg ≤ g₁`,
1. at least `gg K` good positions (`Prop3_1.Gset`);
2. `0 ≤ a_l ≤ Λ₀ K`;
3. the covering condition (3.4) with `a_* = a_l` and `Λ = Λ₀`.

`C_λ` bounds `(1/c_λ + 1) J_max` with `c_λ = -log₂(1-λ)`, `J_max = -log₂ λ` (as in
`seg_ord_info_le`); `he`, `he'`, `hBK` are the choices of `ε, ε', B, K` in the proof of
Proposition 4.5. -/
theorem prop4_5_A45 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) {l : ℕ} {g : M.Φ}
    (hsel : π.selected l g) {gg Cl : ℝ} (hgg : gg ≤ σ.g1) (hlam : 0 < σ.lam)
    (hlam' : σ.lam < 1)
    (hCl : (1 / (-Real.logb 2 (1 - σ.lam)) + 1) * (-Real.logb 2 σ.lam) ≤ Cl) (hB : 1 ≤ σ.B)
    (he : 2 * σ.e ≤ Prop3_1.nu σ.α gg / 4) (he' : Cl * σ.e' ≤ Prop3_1.nu σ.α gg / 4)
    (hBK : Cl * ((σ.Q : ℝ) + 2) * ((Cl + σ.e) * σ.K / σ.B + 2) ≤
      Prop3_1.nu σ.α gg * σ.K / 2) :
    gg * σ.K ≤ ((Prop3_1.Gset ((sdOf π l M.T Prod.fst σ.lam0).σ (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).Pf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).Sf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).nf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).major (π.hist l g)) σ.α σ.γ σ.r0 ⟨g, rfl⟩).card : ℝ) ∧
      0 ≤ aSeg π M.T Prod.fst l g ∧ aSeg π M.T Prod.fst l g ≤ lam0Cov Cl σ.e σ.Q * σ.K ∧
      Prop3_1.Cover ((sdOf π l M.T Prod.fst σ.lam0).σ (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).Pf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).Sf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).nf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).major (π.hist l g))
        σ.α σ.γ σ.r0 σ.B (Prop3_1.nu σ.α gg) (lam0Cov Cl σ.e σ.Q) σ.K ⟨g, rfl⟩
        (aSeg π M.T Prod.fst l g) := by
  obtain ⟨hl, hS⟩ := (sel_iff_A π hI l g).1 hsel
  have hJ : ∀ i, 0 ≤ (pth M σ g).J i := fun i => by
    show 0 ≤ M.T.J i g
    exact M.T.infoP_nonneg _ i g
  have hcl : 0 < -Real.logb 2 (1 - σ.lam) := Segments.neg_logb_one_sub_pos hlam hlam'
  have hJm : 0 ≤ -Real.logb 2 σ.lam := by
    have := Real.logb_nonpos (b := 2) one_lt_two hlam.le hlam'.le
    linarith
  have hord : ∀ i, (pth M σ g).ord i →
      -Real.logb 2 (1 - σ.lam) ≤ (pth M σ g).J i ∧ (pth M σ g).J i ≤ -Real.logb 2 σ.lam := by
    intro i h
    have h' : σ.lam ≤ M.T.sb i g := h
    exact ⟨M.T.J_ge_of_sb h', M.T.J_le_of_sb h' hlam⟩
  obtain ⟨ha, hb, hc⟩ := prop4_5_cover (pth M σ g) (fun i => σ.lam0 ≤ M.T.sb i g) rfl hJ hcl hJm
    hord hCl (ν := Prop3_1.nu σ.α gg) hS hB he he' hBK
  have hΛ0 : 0 ≤ lam0Cov Cl σ.e σ.Q := le_trans zero_le_one (one_le_lam0Cov _ _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) the good positions
    refine le_trans (mul_le_mul_of_nonneg_right hgg (Nat.cast_nonneg _)) (le_trans hc ?_)
    refine Nat.cast_le.2 ?_
    apply Finset.card_le_card_of_injOn (fun p => p - dpt M σ l g)
    · intro p hp0
      simp only [Finset.mem_coe, mem_filter, mem_range] at hp0
      exact (mem_Gset_A45 π hI hl hp0.1 hp0.2.1 hp0.2.2).2
    · intro p hp0 p' hp0' he0
      simp only [Finset.mem_coe, mem_filter, mem_range] at hp0 hp0'
      obtain ⟨h1, -⟩ := (inSeg_iff_A45 hl (show p < M.stop g from hp0.1)).1 hp0.2.1
      obtain ⟨h2, -⟩ := (inSeg_iff_A45 hl (show p' < M.stop g from hp0'.1)).1 hp0'.2.1
      have he1 : p - dpt M σ l g = p' - dpt M σ l g := he0
      omega
  · -- (2) `0 ≤ a_l`
    unfold aSeg
    exact sum_nonneg fun p _ => M.T.infoP_nonneg _ p g
  · -- (2) `a_l ≤ Λ₀ K`
    rw [aSeg_A45 π hI hl g]
    exact hb
  · -- (3) the covering condition (3.4)
    unfold Prop3_1.Cover
    intro E hE1 hE2
    have hEn : ∀ p ∈ E, p + σ.B + dpt M σ l g ≤ dpt M σ (l + 1) g := by
      intro p hp
      have h1 : p + σ.B ≤ nE π l g Prod.fst := hE1 p hp
      rw [nE_A45 π hI] at h1
      have := dpt_mono (σ := σ) l g
      omega
    have hF1 : ∀ t ∈ E.image (fun p => p + dpt M σ l g), ∀ i ∈ Ico t (t + σ.B),
        i < (pth M σ g).n ∧ (pth M σ g).InSeg σ.K (TreeInput.bU σ.o σ.K (l + 1)) i := by
      intro t ht i hi
      obtain ⟨p, hp, hpt⟩ := mem_image.1 ht
      have hpt' : p + dpt M σ l g = t := hpt
      have h1 := hEn p hp
      have hi' := mem_Ico.1 hi
      have hmem : i ∈ Ico (dpt M σ l g) (dpt M σ (l + 1) g) := mem_Ico.2 ⟨by omega, by omega⟩
      rw [← seg_eq_A45 hl g, mem_filter, mem_range] at hmem
      exact hmem
    have hF2 : ∀ t ∈ E.image (fun p => p + dpt M σ l g),
        ∀ t' ∈ E.image (fun p => p + dpt M σ l g), t < t' → t + σ.B ≤ t' := by
      intro t ht t' ht' hlt
      obtain ⟨p, hp, hpt⟩ := mem_image.1 ht
      obtain ⟨p', hp', hpt'⟩ := mem_image.1 ht'
      have e1 : p + dpt M σ l g = t := hpt
      have e2 : p' + dpt M σ l g = t' := hpt'
      have := hE2 p hp p' hp' (by omega)
      omega
    have ha' := ha (E.image fun p => p + dpt M σ l g) hF1 hF2
    rw [← aSeg_A45 π hI hl g, card_image_of_injective _ (add_left_injective _)] at ha'
    refine le_trans ha' (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hΛ0))
    refine Nat.cast_le.2 ?_
    apply Finset.card_le_card_of_injOn (fun p => p - dpt M σ l g)
    · intro p hp0
      simp only [Finset.mem_coe, mem_filter, mem_range] at hp0
      obtain ⟨hpn, hin, hgd, hW⟩ := hp0
      obtain ⟨hdp, hG⟩ := mem_Gset_A45 π hI hl hpn hin hgd
      simp only [Finset.mem_coe, mem_filter]
      refine ⟨hG, fun q hq hqp => hW ?_⟩
      exact mem_biUnion.2 ⟨q + dpt M σ l g, mem_image.2 ⟨q, hq, rfl⟩,
        mem_Ico.2 ⟨by omega, by omega⟩⟩
    · intro p hp0 p' hp0' he0
      simp only [Finset.mem_coe, mem_filter, mem_range] at hp0 hp0'
      obtain ⟨h1, -⟩ := (inSeg_iff_A45 hl (show p < M.stop g from hp0.1)).1 hp0.2.1
      obtain ⟨h2, -⟩ := (inSeg_iff_A45 hl (show p' < M.stop g from hp0'.1)).1 hp0'.2.1
      have he1 : p - dpt M σ l g = p' - dpt M σ l g := he0
      omega

/-- **The hypothesis `h45` of `prop31At_of`** for a process on the input of a tree model (with
`K = σ.K`, `Λ = Λ₀ = lam0Cov C_λ ε Q`). -/
theorem h45_A45 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) {gg Cl : ℝ}
    (hgg : gg ≤ σ.g1) (hlam : 0 < σ.lam) (hlam' : σ.lam < 1)
    (hCl : (1 / (-Real.logb 2 (1 - σ.lam)) + 1) * (-Real.logb 2 σ.lam) ≤ Cl) (hB : 1 ≤ σ.B)
    (he : 2 * σ.e ≤ Prop3_1.nu σ.α gg / 4) (he' : Cl * σ.e' ≤ Prop3_1.nu σ.α gg / 4)
    (hBK : Cl * ((σ.Q : ℝ) + 2) * ((Cl + σ.e) * σ.K / σ.B + 2) ≤
      Prop3_1.nu σ.α gg * σ.K / 2) :
    ∀ l g, π.selected l g →
      gg * σ.K ≤ ((Prop3_1.Gset ((sdOf π l M.T Prod.fst σ.lam0).σ (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).Pf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).Sf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).nf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).major (π.hist l g)) σ.α σ.γ σ.r0 ⟨g, rfl⟩).card : ℝ) ∧
      0 ≤ aSeg π M.T Prod.fst l g ∧ aSeg π M.T Prod.fst l g ≤ lam0Cov Cl σ.e σ.Q * σ.K ∧
      Prop3_1.Cover ((sdOf π l M.T Prod.fst σ.lam0).σ (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).Pf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).Sf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).nf (π.hist l g)) ((sdOf π l M.T Prod.fst σ.lam0).major (π.hist l g))
        σ.α σ.γ σ.r0 σ.B (Prop3_1.nu σ.α gg) (lam0Cov Cl σ.e σ.Q) σ.K ⟨g, rfl⟩
        (aSeg π M.T Prod.fst l g) :=
  fun l g hs => prop4_5_A45 π hI hs hgg hlam hlam' hCl hB he he' hBK

end A

end Prop6_2
end Halving
