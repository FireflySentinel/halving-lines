module

public import Halving.Prop6_2.Averages
public import Halving.Prop6_2.SegmentEnd

/-!
# Proposition 6.2: auxiliary facts

Resampling one random choice (`upd`) does not change the histories of the same and earlier
segments; the segment-local objects of the resampled processes; flag-level formulas for the tree
of a selected segment; the two horizontal children; both horizontal children heavy; the two densities (proof of
Proposition 6.2).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Prop6_2
namespace Eq3_7

open Finset Process HorizInfo

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-! ## Congruence of the segment-local objects -/

/-- `kl_eq3_7` as a function of the law and the three coordinates. -/
def kl_eq3_7F (σ s x y : Φ → ℝ) (θW θZ : ℕ → ℝ) (B r i j : ℕ) (ω : Φ) : ℝ :=
  MutualInfo.klCond σ
      (fun g' => (ccell (i + r) (s g'),
        gc (θW j) (-((i + j + r : ℕ) : ℤ)) (Covariance.Wfun s x y j g')))
      (fun g' => ccell (j + r) (x g'))
      (fun g' => (ccell j (x g'), ccell i (s g'), gc (θW j) ((B : ℤ) - i - j) (Covariance.Wfun s x y j g')))
      ω +
    MutualInfo.condExp σ
      (fun g' => (ccell i (s g'), ccell j (x g'), gc (θW j) ((B : ℤ) - i - j) (Covariance.Wfun s x y j g'),
        ccell (j + r) (x g')))
      (fun ω' =>
        if (ccell i (s ω'), ccell j (x ω'), gc (θZ i) ((B : ℤ) - i - j) (Covariance.Zfun s x y i ω')) =
            (ccell i (s ω), ccell j (x ω), gc (θZ i) ((B : ℤ) - i - j) (Covariance.Zfun s x y i ω)) then
          MutualInfo.klCond σ (fun g' => ccell (i + r) (s g'))
            (fun g' => (ccell (j + r) (x g'),
              gc (θZ i) (-((i + j + r : ℕ) : ℤ)) (Covariance.Zfun s x y i g')))
            (fun g' => (ccell i (s g'), ccell j (x g'),
              gc (θZ i) ((B : ℤ) - i - j) (Covariance.Zfun s x y i g'))) ω'
        else 0) ω

theorem kl_eq3_7_eq (π : Proc N Φ C) (l : ℕ) (g : Φ) :
    kl_eq3_7 π l g = kl_eq3_7F (sig π l g) (sN π l g) (xN π l g) (yN π l g) := rfl

theorem kl_eq3_7_congr {π₁ π₂ : Proc N Φ C} {l₁ l₂ : ℕ} {g₁ g₂ : Φ}
    (h1 : sig π₁ l₁ g₁ = sig π₂ l₂ g₂) (h2 : sN π₁ l₁ g₁ = sN π₂ l₂ g₂)
    (h3 : xN π₁ l₁ g₁ = xN π₂ l₂ g₂) (h4 : yN π₁ l₁ g₁ = yN π₂ l₂ g₂) :
    kl_eq3_7 π₁ l₁ g₁ = kl_eq3_7 π₂ l₂ g₂ := by
  rw [kl_eq3_7_eq, kl_eq3_7_eq, h1, h2, h3, h4]

theorem Xn_congr {π₁ π₂ : Proc N Φ C} {l₁ l₂ : ℕ} {g₁ g₂ : Φ}
    (h3 : xN π₁ l₁ g₁ = xN π₂ l₂ g₂) : Xn π₁ l₁ g₁ = Xn π₂ l₂ g₂ := by
  funext j ω
  simp only [Xn, h3]

theorem Sn_congr {π₁ π₂ : Proc N Φ C} {l₁ l₂ : ℕ} {g₁ g₂ : Φ}
    (h2 : sN π₁ l₁ g₁ = sN π₂ l₂ g₂) : Sn π₁ l₁ g₁ = Sn π₂ l₂ g₂ := by
  funext j ω
  simp only [Sn, h2]

/-! ## Dyadic cells -/

theorem ccell_zero (t : ℝ) : ccell 0 t = 0 := by
  unfold ccell
  split_ifs with ht
  · have : Covariance.dcell 0 t = 0 := by
      unfold Covariance.dcell
      rw [pow_zero, one_mul, Int.floor_eq_iff]
      exact ⟨by exact_mod_cast ht.1, by simpa using ht.2⟩
    rw [this]; rfl
  · rfl

theorem dcell_succ_div (j : ℕ) (t : ℝ) : Covariance.dcell (j + 1) t / 2 = Covariance.dcell j t := by
  unfold Covariance.dcell
  exact (Rectangles.floor_half t j).symm

theorem dcell_nonneg {t : ℝ} (ht : 0 ≤ t) (j : ℕ) : 0 ≤ Covariance.dcell j t := by
  unfold Covariance.dcell
  exact Int.floor_nonneg.2 (by positivity)

theorem ccell_parent (j : ℕ) (t : ℝ) : ccell (j + 1) t / 2 = ccell j t := by
  unfold ccell
  split_ifs with ht
  · have h1 := dcell_succ_div j t
    have h0 := dcell_nonneg ht.1 (j + 1)
    rw [← h1]
    omega
  · rfl

theorem dyadic_Xn (π : Proc N Φ C) (l : ℕ) (g : Φ) : MutualInfo.DyadicCells (Xn π l g) :=
  ⟨fun ω => ccell_zero _, fun k ω => ccell_parent k _⟩

theorem dyadic_Sn (π : Proc N Φ C) (l : ℕ) (g : Φ) : MutualInfo.DyadicCells (Sn π l g) :=
  ⟨fun ω => ccell_zero _, fun k ω => ccell_parent k _⟩

theorem ccell_eq {t : ℝ} (ht : 0 ≤ t ∧ t < 1) (j : ℕ) : ccell j t = (Covariance.dcell j t).toNat := by
  unfold ccell; rw [if_pos ht]

theorem ccell_inj {t t' : ℝ} (ht : 0 ≤ t ∧ t < 1) (ht' : 0 ≤ t' ∧ t' < 1) {j : ℕ}
    (h : ccell j t = ccell j t') : Covariance.dcell j t = Covariance.dcell j t' := by
  rw [ccell_eq ht, ccell_eq ht'] at h
  have h0 := dcell_nonneg ht.1 j
  have h0' := dcell_nonneg ht'.1 j
  omega

/-! ## Resampling the scale of one segment -/

section Upd

variable (π : Proc N Φ C) (l : ℕ) (s : Fin π.nR)

theorem stepRec_updS {m : ℕ} (hm : m ≠ l) : (updS π l s).stepRec m = π.stepRec m := by
  have e : (updS π l s).θ m = π.θ m := by
    funext h'
    simp [updS, hm]
  have e1 : (updS π l s).stepRec m =
      ({ π with θ := fun _ => (updS π l s).θ m } : Proc N Φ C).stepRec m := rfl
  have e2 : π.stepRec m = ({ π with θ := fun _ => π.θ m } : Proc N Φ C).stepRec m := rfl
  rw [e1, e2, e]

theorem RecF_updS : ∀ m, m ≤ l → (updS π l s).RecF m = π.RecF m
  | 0, _ => rfl
  | m + 1, hm => by
    funext p c
    rw [Proc.RecF_succ, Proc.RecF_succ, RecF_updS m (by omega), stepRec_updS π l s (by omega)]
    rfl

theorem θ_updS (h : C × List (SegRec N)) :
    (updS π l s).θ l h = ((π.θ l h).1, (π.θ l h).2.1, s) := by
  simp [updS]

theorem sameShift_updS : SameShift l (updS π l s) π :=
  ⟨rfl, rfl, RecF_updS π l s l le_rfl, fun h => by rw [θ_updS], fun h => by rw [θ_updS]⟩

theorem hyp_updS (hH : π.Hyp) : (updS π l s).Hyp :=
  ⟨hH.x_mem, hH.A_ge, hH.wc_pos, hH.mem_cell, hH.cell_disj, hH.cell_nest⟩

theorem Dsc_updS (g : Φ) : (updS π l s).Dsc l g = Rectangles.Dh π.δK (s : ℕ) := by
  unfold Proc.Dsc Proc.scale
  rw [θ_updS]
  rfl

end Upd

/-! ## Two processes agreeing up to the shifts of segment `l+1` -/

section Same

theorem sameShift_mk {l : ℕ} {π₁ π₂ : Proc N Φ C} (h : SameShift l π₁ π₂) :
    ∃ (I : Input N Φ C) (P : Params)
      (θ₁ θ₂ : ℕ → C × List (SegRec N) → Fin (2 ^ P.J) × Fin (2 ^ P.J) × Fin P.nR),
      π₁ = ⟨I, P, θ₁⟩ ∧ π₂ = ⟨I, P, θ₂⟩ ∧
      (⟨I, P, θ₁⟩ : Proc N Φ C).RecF l = (⟨I, P, θ₂⟩ : Proc N Φ C).RecF l ∧
      ∀ h, (θ₁ l h).1 = (θ₂ l h).1 ∧ (θ₁ l h).2.1 = (θ₂ l h).2.1 := by
  obtain ⟨hI, hP, hR, hx, hy⟩ := h
  rcases π₁ with ⟨I₁, P₁, θ₁⟩
  rcases π₂ with ⟨I₂, P₂, θ₂⟩
  dsimp only at hI hP hx hy
  subst hI; subst hP
  exact ⟨I₁, P₁, θ₁, θ₂, rfl, rfl, hR, fun h => ⟨Fin.ext (hx h), Fin.ext (hy h)⟩⟩

theorem sameUpTo_mk {l : ℕ} {π₁ π₂ : Proc N Φ C} (h : SameUpTo l π₁ π₂) :
    ∃ (I : Input N Φ C) (P : Params)
      (θ₁ θ₂ : ℕ → C × List (SegRec N) → Fin (2 ^ P.J) × Fin (2 ^ P.J) × Fin P.nR),
      π₁ = ⟨I, P, θ₁⟩ ∧ π₂ = ⟨I, P, θ₂⟩ ∧
      (⟨I, P, θ₁⟩ : Proc N Φ C).RecF l = (⟨I, P, θ₂⟩ : Proc N Φ C).RecF l ∧
      θ₁ l = θ₂ l := by
  obtain ⟨⟨hI, hP, hR, hx, hy⟩, hs⟩ := h
  rcases π₁ with ⟨I₁, P₁, θ₁⟩
  rcases π₂ with ⟨I₂, P₂, θ₂⟩
  dsimp only at hI hP hx hy hs
  subst hI; subst hP
  refine ⟨I₁, P₁, θ₁, θ₂, rfl, rfl, hR, ?_⟩
  funext h
  exact Prod.ext (Fin.ext (hx h)) (Prod.ext (Fin.ext (hy h)) (Fin.ext (hs h)))

theorem SameUpTo.toShift' {l : ℕ} {π₁ π₂ : Proc N Φ C} (h : SameUpTo l π₁ π₂) :
    SameShift l π₁ π₂ := h.toSameShift

theorem SameShift.symm' {l : ℕ} {π₁ π₂ : Proc N Φ C} (h : SameShift l π₁ π₂) :
    SameShift l π₂ π₁ :=
  ⟨h.input.symm, h.params.symm, h.recs.symm, fun h' => (h.shx h').symm,
    fun h' => (h.shy h').symm⟩

theorem SameShift.trans' {l : ℕ} {π₁ π₂ π₃ : Proc N Φ C} (h : SameShift l π₁ π₂)
    (h' : SameShift l π₂ π₃) : SameShift l π₁ π₃ :=
  ⟨h.input.trans h'.input, h.params.trans h'.params, h.recs.trans h'.recs,
    fun x => (h.shx x).trans (h'.shx x), fun x => (h.shy x).trans (h'.shy x)⟩

variable {l : ℕ} {π₁ π₂ : Proc N Φ C} (hS : SameShift l π₁ π₂)
include hS

theorem ss_hist : π₁.hist l = π₂.hist l := by
  obtain ⟨I, P, θ₁, θ₂, rfl, rfl, hR, -⟩ := sameShift_mk hS
  funext g
  unfold Proc.hist Proc.histW
  rw [hR]

theorem ss_μ : π₁.μ = π₂.μ := by
  obtain ⟨I, P, θ₁, θ₂, rfl, rfl, -, -⟩ := sameShift_mk hS
  rfl

theorem ss_selected : π₁.selected l = π₂.selected l := by
  obtain ⟨I, P, θ₁, θ₂, rfl, rfl, -, -⟩ := sameShift_mk hS
  rfl

theorem ss_vOf : π₁.vOf l = π₂.vOf l := by
  have hh := ss_hist hS
  obtain ⟨I, P, θ₁, θ₂, rfl, rfl, -, -⟩ := sameShift_mk hS
  funext g
  unfold Proc.vOf
  rw [hh]
  rfl

theorem ss_Qc : Qc π₁ l = Qc π₂ l := by
  have hh := ss_hist hS
  have hv := ss_vOf hS
  obtain ⟨I, P, θ₁, θ₂, rfl, rfl, -, hsh⟩ := sameShift_mk hS
  funext g j g'
  unfold Qc
  rw [hh, hv]
  have hX : ∀ h, (Proc.mk I P θ₁).rootX l h = (Proc.mk I P θ₂).rootX l h := by
    intro h
    show hx0 h - frac P.J (θ₁ l h).1 * hρ h = hx0 h - frac P.J (θ₂ l h).1 * hρ h
    rw [(hsh h).1]
  have hY : ∀ h c v, (Proc.mk I P θ₁).rootY l h c v = (Proc.mk I P θ₂).rootY l h c v := by
    intro h c v
    show (v : ℝ) * (Proc.mk I P θ₁).sh (hρ h) c - frac P.J (θ₁ l h).2.1 * (Proc.mk I P θ₁).sh (hρ h) c =
      (v : ℝ) * (Proc.mk I P θ₂).sh (hρ h) c - frac P.J (θ₂ l h).2.1 * (Proc.mk I P θ₂).sh (hρ h) c
    rw [(hsh h).2]
    rfl
  unfold Proc.cellAt
  rw [hX, hY]
  rfl

theorem ss_atom : π₁.atom l = π₂.atom l := by
  have hh := ss_hist hS
  have hv := ss_vOf hS
  obtain ⟨I, P, θ₁, θ₂, rfl, rfl, hR, -⟩ := sameShift_mk hS
  funext g
  unfold Proc.atom Proc.atomW
  rw [hh, hv, hR]
  rfl

theorem ss_sameV : sameV π₁ l = sameV π₂ l := by
  funext g j
  unfold sameV
  rw [ss_atom hS, ss_Qc hS]

theorem ss_other : other π₁ l = other π₂ l := by
  funext g j
  unfold other
  rw [ss_atom hS, ss_Qc hS]

end Same

/-! ## The atom of a selected segment and its tree, on flags -/

section Atom

variable {π : Proc N Φ C}

theorem mem_atom' {l : ℕ} {g g' : Φ} : g' ∈ π.atom l g ↔
    (π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧ π.vOf l g' = π.vOf l g) ∧
      π.selected l g' := by
  rw [π.mem_atom l g g']
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(π.obs32_eq l g' g).1 h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(π.obs32_eq l g' g).2 h1, h2⟩

theorem atom_eq_of_mem {l : ℕ} {g g' : Φ} (h : g' ∈ π.atom l g) : π.atom l g' = π.atom l g := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := mem_atom'.1 h
  ext x
  rw [mem_atom', mem_atom', h1, h2, h3]

theorem Qc_eq_of_mem {l : ℕ} {g g' : Φ} (h : g' ∈ π.atom l g) : Qc π l g' = Qc π l g := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := mem_atom'.1 h
  funext j x
  unfold Qc
  rw [h1, h2, h3]

theorem hist_of_mem {l : ℕ} {g g' : Φ} (h : g' ∈ π.atom l g) : π.hist l g' = π.hist l g :=
  (mem_atom'.1 h).1.1

theorem sel_of_mem {l : ℕ} {g g' : Φ} (h : g' ∈ π.atom l g) : π.selected l g' :=
  (mem_atom'.1 h).2

theorem sum_sub_fiber {L : Finset (Fin N)} {A : Finset Φ} (P : Φ → Fin N)
    (hA : ∀ g ∈ A, P g ∈ L) (R : Fin N → Prop) (f : Φ → ℝ) :
    ∑ q ∈ (univ : Finset {q // q ∈ L}).filter (fun q => R q.1),
        ∑ g ∈ A.filter (fun g => P g = q.1), f g =
      ∑ g ∈ A.filter (fun g => R (P g)), f g := by
  rw [Finset.sum_filter]
  rw [Finset.sum_coe_sort L (fun p => if R p then ∑ g ∈ A.filter (fun g => P g = p), f g else 0)]
  have e : ∀ p ∈ L, (if R p then ∑ g ∈ A.filter (fun g => P g = p), f g else 0) =
      ∑ g ∈ (A.filter (fun g => R (P g))).filter (fun g => P g = p), f g := by
    intro p _
    split_ifs with hR
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext g
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hR⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · symm
      refine Finset.sum_eq_zero fun g hg => ?_
      rw [mem_filter, mem_filter] at hg
      exact absurd (hg.2 ▸ hg.1.2) hR
  rw [Finset.sum_congr rfl e]
  exact Finset.sum_fiberwise_of_maps_to (fun g hg => hA g (mem_filter.1 hg).1) f

variable (hH : π.Hyp)

theorem tree_sum_eq {l : ℕ} {g : Φ} (hs : π.selected l g) (R : Fin N → Prop) :
    ∑ q ∈ (univ : Finset {q // q ∈ π.locOf l g}).filter (fun q => R q.1),
        (Proc.treeOf hH l g).σ q =
      (∑ g' ∈ (π.atom l g).filter (fun g' => R (π.P g')), π.μ g') /
        ∑ g' ∈ π.atom l g, π.μ g' := by
  rw [Finset.sum_congr rfl fun q _ => Proc.sigmaE_eq hH l g hs q, ← Finset.sum_div]
  congr 1
  exact sum_sub_fiber π.P (fun g' hg' => Proc.atom_sub_loc hH l g g' hg') R π.μ

theorem ptOf_val (l : ℕ) (g : Φ) : (Proc.ptOf hH l g).1 = π.P g := rfl

theorem atom_mass_pos {l : ℕ} {g : Φ} (hs : π.selected l g) : 0 < ∑ g' ∈ π.atom l g, π.μ g' :=
  lt_of_lt_of_le (π.μ_pos g)
    (single_le_sum (fun g' _ => (π.μ_pos g').le) (π.self_mem_atom l g hs))

/-- The flags of the atom in the cell `Q_j(P)`. -/
def Qat (π : Proc N Φ C) (l : ℕ) (g : Φ) (j : ℕ) : Finset Φ :=
  (π.atom l g).filter fun g' => Qc π l g j g' = Qc π l g j g

theorem ss_Qat {l : ℕ} {π₁ π₂ : Proc N Φ C} (hS : SameShift l π₁ π₂) : Qat π₁ l = Qat π₂ l := by
  funext g j
  unfold Qat
  rw [ss_atom hS, ss_Qc hS]

theorem px_eq {l : ℕ} {g : Φ} (hs : π.selected l g) (j : ℕ) :
    px hH l g j = (∑ g' ∈ sameV π l g j, π.μ g') / ∑ g' ∈ Qat π l g j, π.μ g' := by
  have hZ := atom_mass_pos hs
  obtain ⟨R1, hR1⟩ : ∃ R : Fin N → Prop, R = fun p =>
      π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j p =
        π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g) ∧
      (π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) (j + 1) p).1 =
        (π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) (j + 1) (π.P g)).1 := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R : Fin N → Prop, R = fun p =>
      π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j p =
        π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g) := ⟨_, rfl⟩
  have h1 := tree_sum_eq hH hs R1
  have h2 := tree_sum_eq hH hs R2
  have e1 : (Finset.univ.filter (fun q : {q // q ∈ π.locOf l g} =>
      (Proc.treeOf hH l g).cell j q = (Proc.treeOf hH l g).cell j (Proc.ptOf hH l g) ∧
        ((Proc.treeOf hH l g).cell (j + 1) q).1 =
          ((Proc.treeOf hH l g).cell (j + 1) (Proc.ptOf hH l g)).1)) =
      Finset.univ.filter (fun q => R1 q.1) := by
    ext q; simp only [mem_filter, mem_univ, true_and, hR1]; exact Iff.rfl
  have e2 : (Proc.treeOf hH l g).node j (Proc.ptOf hH l g) =
      Finset.univ.filter (fun q => R2 q.1) := by
    ext q; simp only [Rectangles.Tree.mem_node, mem_filter, mem_univ, true_and, hR2]; exact Iff.rfl
  have e3 : (π.atom l g).filter (fun g' => R1 (π.P g')) = sameV π l g j := by
    ext x; unfold sameV Qc; rw [mem_filter, mem_filter, hR1]
  have e4 : (π.atom l g).filter (fun g' => R2 (π.P g')) = Qat π l g j := by
    ext x; unfold Qat Qc; rw [mem_filter, mem_filter, hR2]
  unfold px Rectangles.Tree.mass
  rw [e1, e2, h1, h2, e3, e4, div_div_div_cancel_right₀ hZ.ne']

theorem mass_eq {l : ℕ} {g : Φ} (hs : π.selected l g) (j : ℕ) :
    (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g) =
      (∑ g' ∈ Qat π l g j, π.μ g') / ∑ g' ∈ π.atom l g, π.μ g' := by
  obtain ⟨R2, hR2⟩ : ∃ R : Fin N → Prop, R = fun p =>
      π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j p =
        π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g) := ⟨_, rfl⟩
  have h2 := tree_sum_eq hH hs R2
  have e2 : (Proc.treeOf hH l g).node j (Proc.ptOf hH l g) =
      Finset.univ.filter (fun q => R2 q.1) := by
    ext q; simp only [Rectangles.Tree.mem_node, mem_filter, mem_univ, true_and, hR2]; exact Iff.rfl
  have e4 : (π.atom l g).filter (fun g' => R2 (π.P g')) = Qat π l g j := by
    ext x; unfold Qat Qc; rw [mem_filter, mem_filter, hR2]
  unfold Rectangles.Tree.mass
  rw [e2, h2, e4]

theorem uInfo_eq (l : ℕ) (g : Φ) (j : ℕ) : Proc.uInfo hH l g j = -Real.logb 2 (px hH l g j) := rfl

theorem sameV_sub (l : ℕ) (g : Φ) (j : ℕ) : sameV π l g j ⊆ Qat π l g j := by
  intro x hx
  unfold sameV at hx; unfold Qat
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1⟩

theorem other_sub (l : ℕ) (g : Φ) (j : ℕ) : other π l g j ⊆ Qat π l g j := by
  intro x hx
  unfold other at hx; unfold Qat
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1⟩

theorem Qat_split (l : ℕ) (g : Φ) (j : ℕ) :
    ∑ g' ∈ Qat π l g j, π.μ g' = ∑ g' ∈ sameV π l g j, π.μ g' + ∑ g' ∈ other π l g j, π.μ g' := by
  have := Finset.sum_filter_add_sum_filter_not (Qat π l g j)
    (fun g' => (Qc π l g (j + 1) g').1 = (Qc π l g (j + 1) g).1) π.μ
  rw [← this]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [Qat, sameV, mem_filter, and_assoc]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [Qat, other, mem_filter, and_assoc]

/-- The leaf of `P`, as flags. -/
def leafset (l : ℕ) (g : Φ) : Finset Φ :=
  (π.atom l g).filter (fun g' => Qc π l g (Proc.leafDepth hH l g) g' =
    Qc π l g (Proc.leafDepth hH l g) g)

theorem leaf_mass_le {l : ℕ} {g : Φ} (hs : π.selected l g) :
    Proc.leafMass hH l g * (∑ x ∈ π.atom l g, π.μ x) ≤ ∑ g' ∈ leafset hH l g, π.μ g' := by
  have hZ := atom_mass_pos hs
  have e1 : Proc.leafMass hH l g = ∑ q ∈ (Proc.treeOf hH l g).node (Proc.leafDepth hH l g)
      (Proc.ptOf hH l g), (∑ g' ∈ (π.atom l g).filter (fun g' => π.P g' = q.1), π.μ g') /
        ∑ x ∈ π.atom l g, π.μ x := by
    unfold Proc.leafMass Rectangles.Tree.mass
    exact Finset.sum_congr rfl fun q _ => Proc.sigmaE_eq hH l g hs q
  rw [e1, ← Finset.sum_div, div_mul_cancel₀ _ hZ.ne']
  calc ∑ q ∈ (Proc.treeOf hH l g).node (Proc.leafDepth hH l g) (Proc.ptOf hH l g),
        ∑ g' ∈ (π.atom l g).filter (fun g' => π.P g' = q.1), π.μ g'
      = ∑ q ∈ (Proc.treeOf hH l g).node (Proc.leafDepth hH l g) (Proc.ptOf hH l g),
          ∑ g' ∈ π.atom l g, (if π.P g' = q.1 then π.μ g' else 0) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_filter _ _
    _ = ∑ g' ∈ π.atom l g, ∑ q ∈ (Proc.treeOf hH l g).node (Proc.leafDepth hH l g)
          (Proc.ptOf hH l g), (if π.P g' = q.1 then π.μ g' else 0) := Finset.sum_comm
    _ ≤ ∑ g' ∈ π.atom l g, (if Qc π l g (Proc.leafDepth hH l g) g' =
          Qc π l g (Proc.leafDepth hH l g) g then π.μ g' else 0) := by
        refine Finset.sum_le_sum fun g' hg' => ?_
        have hmem : π.P g' ∈ π.locOf l g := Proc.atom_sub_loc hH l g g' hg'
        have e2 : ∀ q : {q // q ∈ π.locOf l g}, (if π.P g' = q.1 then π.μ g' else 0) =
            if (⟨π.P g', hmem⟩ : {q // q ∈ π.locOf l g}) = q then π.μ g' else 0 := by
          intro q
          have hiff : (π.P g' = q.1) ↔ ((⟨π.P g', hmem⟩ : {q // q ∈ π.locOf l g}) = q) :=
            ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
          by_cases h : π.P g' = q.1
          · rw [if_pos h, if_pos (hiff.1 h)]
          · rw [if_neg h, if_neg (mt hiff.2 h)]
        rw [Finset.sum_congr rfl fun q _ => e2 q, Finset.sum_ite_eq]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (Rectangles.Tree.mem_node.1 h1) h2
        · exact (π.μ_pos g').le
        · exact le_rfl
    _ = ∑ g' ∈ leafset hH l g, π.μ g' := (Finset.sum_filter _ _).symm

theorem leafset_sub {l : ℕ} {g : Φ} {j : ℕ} (hj : j < Proc.leafDepth hH l g) :
    leafset hH l g ⊆ sameV π l g j := by
  intro g' hg'
  unfold leafset at hg'
  rw [Finset.mem_filter] at hg'
  obtain ⟨hA', hq⟩ := hg'
  have hmem : π.P g' ∈ π.locOf l g := Proc.atom_sub_loc hH l g g' hA'
  have hq' : (Proc.treeOf hH l g).cell (Proc.leafDepth hH l g) ⟨π.P g', hmem⟩ =
      (Proc.treeOf hH l g).cell (Proc.leafDepth hH l g) (Proc.ptOf hH l g) := hq
  have hj1 : (Proc.treeOf hH l g).cell (j + 1) ⟨π.P g', hmem⟩ =
      (Proc.treeOf hH l g).cell (j + 1) (Proc.ptOf hH l g) :=
    Rectangles.Tree.cell_le (by omega) hq'
  have hj0 : (Proc.treeOf hH l g).cell j ⟨π.P g', hmem⟩ =
      (Proc.treeOf hH l g).cell j (Proc.ptOf hH l g) :=
    Rectangles.Tree.cell_le (by omega) hq'
  unfold sameV
  rw [Finset.mem_filter]
  exact ⟨hA', hj0, congrArg Prod.fst hj1⟩

theorem leafset_Qc {l : ℕ} {g : Φ} {j : ℕ} (hj : j ≤ Proc.leafDepth hH l g) {g' : Φ}
    (hg' : g' ∈ leafset hH l g) : Qc π l g j g' = Qc π l g j g := by
  unfold leafset at hg'
  rw [Finset.mem_filter] at hg'
  obtain ⟨hA', hq⟩ := hg'
  have hmem : π.P g' ∈ π.locOf l g := Proc.atom_sub_loc hH l g g' hA'
  have hq' : (Proc.treeOf hH l g).cell (Proc.leafDepth hH l g) ⟨π.P g', hmem⟩ =
      (Proc.treeOf hH l g).cell (Proc.leafDepth hH l g) (Proc.ptOf hH l g) := hq
  exact Rectangles.Tree.cell_le hj hq'

/-- Above the leaf the cell `Q_j(P)` has `σ_e`-mass more than `2^{-D}`. -/
theorem mass_gt {l : ℕ} {g : Φ} (hs : π.selected l g) {j : ℕ} (hj : j < Proc.leafDepth hH l g) :
    (2 : ℝ) ^ (-π.Dsc l g) < (∑ g' ∈ Qat π l g j, π.μ g') / ∑ g' ∈ π.atom l g, π.μ g' := by
  have hns := Rectangles.Tree.not_stops_of_lt (T := Proc.treeOf hH l g) hj
  unfold Rectangles.Tree.Stops at hns
  push_neg at hns
  rw [← mass_eq hH hs j]
  exact hns.1

theorem px_le_one {l : ℕ} {g : Φ} (hs : π.selected l g) (j : ℕ) : px hH l g j ≤ 1 := by
  rw [px_eq hH hs]
  have hg : g ∈ sameV π l g j := by
    unfold sameV; rw [mem_filter]; exact ⟨π.self_mem_atom l g hs, rfl, rfl⟩
  have h0 : 0 < ∑ g' ∈ sameV π l g j, π.μ g' :=
    lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun x _ => (π.μ_pos x).le) hg)
  rw [div_le_one (lt_of_lt_of_le h0 (Finset.sum_le_sum_of_subset_of_nonneg (sameV_sub l g j)
    (fun x _ _ => (π.μ_pos x).le)))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (sameV_sub l g j) (fun x _ _ => (π.μ_pos x).le)

/-- On a regular leaf: `0 ≤ u_j ≤ C D` above the leaf. -/
theorem uInfo_bounds {l : ℕ} {g : Φ} (hreg : Proc.Regular hH l g) {j : ℕ}
    (hj : j < Proc.leafDepth hH l g) :
    0 ≤ Proc.uInfo hH l g j ∧ Proc.uInfo hH l g j ≤ π.Cc * π.Dsc l g := by
  have hs := hreg.1
  have hZ := atom_mass_pos hs
  rw [uInfo_eq]
  have hle1 := px_le_one hH hs j
  have hlow : Proc.leafMass hH l g ≤ px hH l g j := by
    rw [px_eq hH hs]
    have h1 := leaf_mass_le hH hs
    have h2 : ∑ g' ∈ leafset hH l g, π.μ g' ≤ ∑ g' ∈ sameV π l g j, π.μ g' :=
      Finset.sum_le_sum_of_subset_of_nonneg (leafset_sub hH hj) (fun x _ _ => (π.μ_pos x).le)
    have h3 : ∑ g' ∈ Qat π l g j, π.μ g' ≤ ∑ g' ∈ π.atom l g, π.μ g' :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => (π.μ_pos x).le)
    have hQ : 0 < ∑ g' ∈ Qat π l g j, π.μ g' := by
      have hg : g ∈ Qat π l g j := by unfold Qat; rw [mem_filter]; exact ⟨π.self_mem_atom l g hs, rfl⟩
      exact lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun x _ => (π.μ_pos x).le) hg)
    rw [le_div_iff₀ hQ]
    have hm0 : 0 ≤ Proc.leafMass hH l g :=
      le_trans (Real.rpow_nonneg (by norm_num) _) hreg.2.2
    nlinarith
  have hpos : 0 < px hH l g j := lt_of_lt_of_le (lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _)
    hreg.2.2) hlow
  constructor
  · have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hpos.le hle1
    linarith
  · have h1 : (2 : ℝ) ^ (-(π.Cc * π.Dsc l g)) ≤ px hH l g j := hreg.2.2.trans hlow
    have h2 := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos two_pos _) hpos).2 h1
    rw [Real.logb_rpow two_pos (by norm_num)] at h2
    linarith

end Atom

/-! ## Horizontal indices -/

section Horiz

variable {π : Proc N Φ C} (hH : π.Hyp)

include hH in
theorem xN_mem {l : ℕ} {g g' : Φ} (hg' : g' ∈ π.atom l g) :
    0 ≤ xN π l g g' ∧ xN π l g g' < 1 := by
  have hmem : π.P g' ∈ π.locOf l g := Proc.atom_sub_loc hH l g g' hg'
  have h := π.hroot l (Proc.good_of_flag hH l g) ⟨π.P g', hmem⟩
  have hW : 0 < rootW (π.hist l g) := π.rootW_pos (Proc.good_of_flag hH l g)
  unfold xN
  exact ⟨div_nonneg h.1 hW.le, (div_lt_one hW).2 h.2.1⟩

include hH in
theorem Xn_eq_Qc {l : ℕ} {g g' : Φ} (hg' : g' ∈ π.atom l g) (j : ℕ) :
    ((Xn π l g j g' : ℕ) : ℤ) = (Qc π l g j g').1 ∧ 0 ≤ (Qc π l g j g').1 := by
  have hx := xN_mem hH hg'
  have e : (Qc π l g j g').1 = Covariance.dcell j (xN π l g g') := by
    simp only [Qc, Proc.cellAt, Rectangles.dyadicCell]
    unfold Covariance.dcell xN
    rw [← mul_div_assoc]
  have h0 := dcell_nonneg hx.1 j
  unfold Xn
  rw [ccell_eq hx, e, Int.toNat_of_nonneg h0]
  exact ⟨rfl, h0⟩

theorem Qc_half (l : ℕ) (g : Φ) (j : ℕ) (g' : Φ) :
    (Qc π l g (j + 1) g').1 / 2 = (Qc π l g j g').1 := by
  simp only [Qc, Proc.cellAt, Rectangles.dyadicCell]
  rw [mul_div_assoc, mul_div_assoc]
  exact (Rectangles.floor_half _ j).symm

end Horiz

/-! ## Dependence on the flag only through its history -/

section Hist

variable {π : Proc N Φ C}

theorem sig_congr_hist {l : ℕ} {g g₀ : Φ} (h : π.hist l g = π.hist l g₀) : sig π l g = sig π l g₀ := by
  funext g'
  simp only [sig, hm, h]

theorem xN_congr_hist {l : ℕ} {g g₀ : Φ} (h : π.hist l g = π.hist l g₀) : xN π l g = xN π l g₀ := by
  funext g'
  simp only [xN, h]

theorem sN_congr_hist {l : ℕ} {g g₀ : Φ} (h : π.hist l g = π.hist l g₀) : sN π l g = sN π l g₀ := by
  funext g'
  simp only [sN, c0, h]

theorem yN_congr_hist {l : ℕ} {g g₀ : Φ} (h : π.hist l g = π.hist l g₀) : yN π l g = yN π l g₀ := by
  funext g'
  simp only [yN, c0, h]

theorem sig_of_hist {l : ℕ} {g g' : Φ} (h : π.hist l g' = π.hist l g) :
    sig π l g g' = π.μ g' / hm π l g := by
  unfold sig; rw [if_pos h]

theorem sig_eq_zero {l : ℕ} {g g' : Φ} (h : π.hist l g' ≠ π.hist l g) : sig π l g g' = 0 := by
  unfold sig; rw [if_neg h]

theorem sigEl_le {l : ℕ} {g : Φ} (hs : π.selected l g) :
    sigEl π l g ≤ (∑ x ∈ π.atom l g, π.μ x) / hm π l g := by
  unfold sigEl
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := π.atom l g) ?_ ?_) (le_of_eq ?_)
  · intro g' hg'
    rw [Finset.mem_filter] at hg'
    obtain ⟨-, h1, h2, h3', h4'⟩ := hg'
    exact (π.mem_atom l g g').2 ⟨(π.obs32_eq l g' g).2 ⟨h1, h2, h3'⟩, h4'.2 hs⟩
  · intro g' _ _
    exact sig_nonneg π l g g'
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun g' hg' => sig_of_hist (hist_of_mem hg')

end Hist

/-! ## The two horizontal children -/

section Children

variable {π : Proc N Φ C}

theorem child_iff {l : ℕ} {g : Φ} {j : ℕ} {x y z : Φ} (hx : Qc π l g j x = Qc π l g j z)
    (hy : Qc π l g j y = Qc π l g j z)
    (hyz : (Qc π l g (j + 1) y).1 ≠ (Qc π l g (j + 1) z).1) :
    (Qc π l g (j + 1) x).1 ≠ (Qc π l g (j + 1) z).1 ↔
      (Qc π l g (j + 1) x).1 = (Qc π l g (j + 1) y).1 := by
  have h1 := Qc_half (π := π) l g j x
  have h2 := Qc_half (π := π) l g j y
  have h3 := Qc_half (π := π) l g j z
  have ex := congrArg Prod.fst hx
  have ey := congrArg Prod.fst hy
  omega

theorem other_symm {l : ℕ} {g ω : Φ} {j : ℕ} (hs : π.selected l g) (h : ω ∈ other π l g j) :
    g ∈ other π l ω j := by
  unfold other at h ⊢
  rw [mem_filter] at h ⊢
  obtain ⟨hA, hQ, hne⟩ := h
  have hAe := atom_eq_of_mem hA
  have hQe := Qc_eq_of_mem hA
  have hg : g ∈ π.atom l ω := by
    rw [hAe]; exact π.self_mem_atom l g hs
  rw [hQe]
  exact ⟨hg, hQ.symm, fun h' => hne h'.symm⟩

theorem other_eq_sameV {l : ℕ} {g ω : Φ} {j : ℕ} (h : ω ∈ other π l g j) :
    other π l g j = sameV π l ω j := by
  have h' := h
  unfold other at h'
  rw [mem_filter] at h'
  obtain ⟨hA, hQ, hne⟩ := h'
  have hAe := atom_eq_of_mem hA
  have hQe := Qc_eq_of_mem hA
  ext x
  unfold other sameV
  rw [mem_filter, mem_filter, hAe, hQe]
  constructor
  · rintro ⟨hx, hxQ, hxne⟩
    exact ⟨hx, hxQ.trans hQ.symm, (child_iff hxQ hQ hne).1 hxne⟩
  · rintro ⟨hx, hxQ, hxeq⟩
    have hxQ' : Qc π l g j x = Qc π l g j g := hxQ.trans hQ
    exact ⟨hx, hxQ', (child_iff hxQ' hQ hne).2 hxeq⟩

theorem sameV_eq_other {l : ℕ} {g ω : Φ} {j : ℕ} (hs : π.selected l g)
    (h : ω ∈ other π l g j) : sameV π l g j = other π l ω j := by
  have := other_eq_sameV (other_symm hs h)
  exact this.symm

theorem Qat_eq_of_mem {l : ℕ} {g ω : Φ} {j : ℕ} (h : ω ∈ other π l g j) :
    Qat π l g j = Qat π l ω j := by
  have h' := h
  unfold other at h'
  rw [mem_filter] at h'
  obtain ⟨hA, hQ, -⟩ := h'
  have hAe := atom_eq_of_mem hA
  have hQe := Qc_eq_of_mem hA
  ext x
  unfold Qat
  rw [mem_filter, mem_filter, hAe, hQe, hQ]

theorem sum_comp_le (l : ℕ) (g : Φ) (j : ℕ) : ∑ g', comp π l g j g' ≤ 1 := by
  unfold comp
  rw [← Finset.sum_filter]
  rcases (other π l g j).eq_empty_or_nonempty with he | hne
  · have : (univ.filter fun g' => g' ∈ other π l g j) = ∅ := by
      ext x; simp [he]
    rw [this]; simp
  · have hpos : 0 < ∑ x ∈ other π l g j, π.μ x :=
      Finset.sum_pos (fun x _ => π.μ_pos x) hne
    have e : (univ.filter fun g' => g' ∈ other π l g j) = other π l g j := by
      ext x; simp
    rw [e, ← Finset.sum_div, div_self hpos.ne']

theorem comp_nonneg (l : ℕ) (g : Φ) (j : ℕ) (g' : Φ) : 0 ≤ comp π l g j g' := by
  unfold comp
  split_ifs
  · exact div_nonneg (π.μ_pos g').le (Finset.sum_nonneg fun x _ => (π.μ_pos x).le)
  · exact le_rfl

end Children

/-! ## Both horizontal children are heavy (proof of Proposition 6.2) -/

section HP

variable {π : Proc N Φ C} (hH : π.Hyp)

theorem mass_ge_of_sub (σ : Φ → ℝ) (hσ : ∀ ω, 0 ≤ σ ω) (X : Φ → ℕ) (k : ℕ) (s : Finset Φ)
    (hs : ∀ x ∈ s, X x = k) : ∑ x ∈ s, σ x ≤ MutualInfo.mass σ X k := by
  unfold MutualInfo.mass
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
    rw [mem_filter]; exact ⟨mem_univ x, hs x hx⟩) (fun x _ _ => hσ x)

include hH in
theorem Xn_eq_of_Qc {l : ℕ} {g x y : Φ} (hx : x ∈ π.atom l g) (hy : y ∈ π.atom l g) {j : ℕ}
    (h : (Qc π l g j x).1 = (Qc π l g j y).1) : Xn π l g j x = Xn π l g j y := by
  have h1 := (Xn_eq_Qc hH hx j).1
  have h2 := (Xn_eq_Qc hH hy j).1
  have : ((Xn π l g j x : ℕ) : ℤ) = ((Xn π l g j y : ℕ) : ℤ) := by rw [h1, h2, h]
  exact_mod_cast this

include hH in
theorem Xn_ne_of_Qc {l : ℕ} {g x y : Φ} (hx : x ∈ π.atom l g) (hy : y ∈ π.atom l g) {j : ℕ}
    (h : (Qc π l g j x).1 ≠ (Qc π l g j y).1) : Xn π l g j x ≠ Xn π l g j y := by
  have h1 := (Xn_eq_Qc hH hx j).1
  have h2 := (Xn_eq_Qc hH hy j).1
  intro he
  apply h
  rw [← h1, ← h2, he]

/-- **Both horizontal children are heavy** at a weight-carrying level. -/
theorem heavy_pair {T : Segments.FlagTree Φ} {dep : C → ℕ} {lamx ε₁ K ca δ : ℝ} {l : ℕ} {g : Φ}
    {j : ℕ} (hreg : Proc.Regular hH l g) (hj : j < Proc.leafDepth hH l g)
    (hpx : ¬ PxBig hH lamx l g j) (hbe : ¬ BeBig π T dep ε₁ K l g)
    (ha : aSeg π T dep l g ≤ ca * K) (hK : 1 ≤ K) (hca : 0 ≤ ca) (hε₁ : 0 ≤ ε₁)
    (hC : 0 ≤ π.Cc) (hδ : 0 ≤ δ) (hl0 : 0 < lamx) (hl1 : lamx ≤ 1)
    (hD0 : 0 ≤ π.Dsc l g) (hD : π.Dsc l g ≤ δ * K) :
    (2 : ℝ) ^ (-((ca + ε₁ + (π.Cc + 1) * δ + Real.logb 2 (1 / lamx)) * K)) ≤
        MutualInfo.mass (sig π l g) (Xn π l g (j + 1)) (2 * Xn π l g j g) ∧
      (2 : ℝ) ^ (-((ca + ε₁ + (π.Cc + 1) * δ + Real.logb 2 (1 / lamx)) * K)) ≤
        MutualInfo.mass (sig π l g) (Xn π l g (j + 1)) (2 * Xn π l g j g + 1) := by
  have hs : π.selected l g := hreg.1
  have hgA : g ∈ π.atom l g := π.self_mem_atom l g hs
  have hZ := atom_mass_pos hs
  have hhm := hm_pos π l g
  set Z := ∑ x ∈ π.atom l g, π.μ x with hZdef
  set θ := (2 : ℝ) ^ (-((ca + ε₁ + (π.Cc + 1) * δ + Real.logb 2 (1 / lamx)) * K)) with hθ
  -- the mass of the atom
  have hse : (2 : ℝ) ^ (-((ca + ε₁) * K)) ≤ Z / hm π l g := by
    have h1 : (2 : ℝ) ^ (-(aSeg π T dep l g + ε₁ * K)) ≤ sigEl π l g := not_lt.1 hbe
    have h2 : (2 : ℝ) ^ (-((ca + ε₁) * K)) ≤ (2 : ℝ) ^ (-(aSeg π T dep l g + ε₁ * K)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    exact h2.trans (h1.trans (sigEl_le hs))
  -- the two children of X_j(P)
  set n := Xn π l g j g with hn
  have hpar : ∀ x, Xn π l g (j + 1) x / 2 = Xn π l g j x := fun x => (dyadic_Xn π l g).parent j x
  -- the child of P
  have hc1 : θ ≤ MutualInfo.mass (sig π l g) (Xn π l g (j + 1)) (Xn π l g (j + 1) g) := by
    have hcl := MutualInfo.child_lower (C := π.Cc) (D := π.Dsc l g) (se := Z / hm π l g)
      (c := Proc.leafMass hH l g) hK hca hε₁ hC hδ hl0 hl1 hD0 hD hse (Or.inl hreg.2.2)
    refine hcl.trans ?_
    have hsub : ∀ x ∈ leafset hH l g, Xn π l g (j + 1) x = Xn π l g (j + 1) g := by
      intro x hx
      have hxA : x ∈ π.atom l g := (Finset.mem_filter.1 hx).1
      exact Xn_eq_of_Qc hH hxA hgA (congrArg Prod.fst (leafset_Qc hH (by omega) hx))
    refine le_trans ?_ (mass_ge_of_sub _ (sig_nonneg π l g) _ _ _ hsub)
    have hsig : ∑ x ∈ leafset hH l g, sig π l g x = (∑ x ∈ leafset hH l g, π.μ x) / hm π l g := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x hx =>
        sig_of_hist (hist_of_mem (Finset.mem_filter.1 hx).1)
    rw [hsig]
    have := leaf_mass_le hH hs
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hhm]
    linarith
  -- the other child
  have hc2 : θ ≤ (∑ x ∈ other π l g j, π.μ x) / hm π l g := by
    have hQ : 0 < ∑ x ∈ Qat π l g j, π.μ x := by
      have hg : g ∈ Qat π l g j := by unfold Qat; rw [mem_filter]; exact ⟨hgA, rfl⟩
      exact lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun x _ => (π.μ_pos x).le) hg)
    have hpx' : px hH l g j ≤ 1 - lamx := not_lt.1 hpx
    rw [px_eq hH hs] at hpx'
    have hsplit := Qat_split (π := π) l g j
    have hoth : lamx * ∑ x ∈ Qat π l g j, π.μ x ≤ ∑ x ∈ other π l g j, π.μ x := by
      rw [div_le_iff₀ hQ] at hpx'
      nlinarith
    have hmg := mass_gt hH hs hj
    have hc : lamx * (2 : ℝ) ^ (-π.Dsc l g) ≤ (∑ x ∈ other π l g j, π.μ x) / Z := by
      rw [le_div_iff₀ hZ]
      have : (2 : ℝ) ^ (-π.Dsc l g) * Z < ∑ x ∈ Qat π l g j, π.μ x := by
        rwa [lt_div_iff₀ hZ] at hmg
      nlinarith
    have hcl := MutualInfo.child_lower (C := π.Cc) (D := π.Dsc l g) (se := Z / hm π l g)
      (c := (∑ x ∈ other π l g j, π.μ x) / Z) hK hca hε₁ hC hδ hl0 hl1 hD0 hD hse (Or.inr hc)
    refine hcl.trans (le_of_eq ?_)
    field_simp
  have hc2' : θ ≤ MutualInfo.mass (sig π l g) (Xn π l g (j + 1))
      (if Xn π l g (j + 1) g = 2 * n then 2 * n + 1 else 2 * n) := by
    refine hc2.trans ?_
    have hsub : ∀ x ∈ other π l g j, Xn π l g (j + 1) x =
        (if Xn π l g (j + 1) g = 2 * n then 2 * n + 1 else 2 * n) := by
      intro x hx
      have hx' := hx
      unfold other at hx'
      rw [mem_filter] at hx'
      obtain ⟨hxA, hxQ, hxne⟩ := hx'
      have e1 : Xn π l g j x = n := Xn_eq_of_Qc hH hxA hgA (congrArg Prod.fst hxQ)
      have e2 : Xn π l g (j + 1) x ≠ Xn π l g (j + 1) g := Xn_ne_of_Qc hH hxA hgA hxne
      have p1 := hpar x
      have p2 := hpar g
      rw [e1] at p1
      rw [← hn] at p2
      split_ifs with hh <;> omega
    refine le_trans (le_of_eq ?_) (mass_ge_of_sub _ (sig_nonneg π l g) _ _ _ hsub)
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x hx =>
      (sig_of_hist (hist_of_mem (Finset.mem_filter.1 hx).1)).symm
  have p2 := hpar g
  rw [← hn] at p2
  by_cases hh : Xn π l g (j + 1) g = 2 * n
  · rw [if_pos hh] at hc2'
    rw [hh] at hc1
    exact ⟨hc1, hc2'⟩
  · rw [if_neg hh] at hc2'
    have hh' : Xn π l g (j + 1) g = 2 * n + 1 := by omega
    rw [hh'] at hc1
    exact ⟨hc2', hc1⟩

end HP

/-! ## The second flag density -/

section Comp

variable {π : Proc N Φ C} (hH : π.Hyp)

/-- The horizontal weight (proof of Proposition 6.2; the second and third exclusions not made). -/
def w0 (T : Segments.FlagTree Φ) (dep : C → ℕ) (lamx ε₁ K : ℝ) (l : ℕ) (g : Φ) (j : ℕ) : ℝ :=
  if ¬ PxBig hH lamx l g j ∧ ¬ BeBig π T dep ε₁ K l g then hw hH l g j else 0

theorem w0_cases {T : Segments.FlagTree Φ} {dep : C → ℕ} {lamx ε₁ K : ℝ} {l : ℕ} {g : Φ} {j : ℕ}
    (h : w0 hH T dep lamx ε₁ K l g j ≠ 0) :
    (¬ PxBig hH lamx l g j ∧ ¬ BeBig π T dep ε₁ K l g) ∧
      (Proc.Regular hH l g ∧ j < Proc.leafDepth hH l g) ∧
        w0 hH T dep lamx ε₁ K l g j = Proc.uInfo hH l g j := by
  unfold w0 at h ⊢
  split_ifs at h ⊢ with hc
  · unfold hw at h ⊢
    split_ifs at h ⊢ with hr
    · exact ⟨hc, hr, rfl⟩
    · exact absurd rfl h
  · exact absurd rfl h

theorem w0_le {T : Segments.FlagTree Φ} {dep : C → ℕ} {lamx ε₁ K : ℝ} {l : ℕ} {g : Φ} {j : ℕ}
    {U : ℝ} (hU : 0 ≤ U) (h : Proc.selected π l g → Proc.uInfo hH l g j = U) :
    w0 hH T dep lamx ε₁ K l g j ≤ U := by
  by_cases h0 : w0 hH T dep lamx ε₁ K l g j = 0
  · rw [h0]; exact hU
  · obtain ⟨-, hr, he⟩ := w0_cases hH h0
    rw [he, h hr.1.1]

theorem w0_nonneg {T : Segments.FlagTree Φ} {dep : C → ℕ} {lamx ε₁ K : ℝ} {l : ℕ} {g : Φ} {j : ℕ} :
    0 ≤ w0 hH T dep lamx ε₁ K l g j := by
  by_cases h0 : w0 hH T dep lamx ε₁ K l g j = 0
  · rw [h0]
  · obtain ⟨-, hr, he⟩ := w0_cases hH h0
    rw [he]; exact (uInfo_bounds hH hr.1 hr.2).1

/-- **The density at the second flag** (proof of Proposition 6.2): at most `1/ln 2` relative to `σ`, carried by
nodes with two heavy children. -/
theorem comp_density {T : Segments.FlagTree Φ} {dep : C → ℕ} {lamx ε₁ K ca δ : ℝ} {l : ℕ}
    (hK : 1 ≤ K) (hca : 0 ≤ ca) (hε₁ : 0 ≤ ε₁) (hC : 0 ≤ π.Cc) (hδ : 0 ≤ δ) (hl0 : 0 < lamx)
    (hl1 : lamx ≤ 1) (ha : ∀ g, π.selected l g → aSeg π T dep l g ≤ ca * K)
    (hD : ∀ g, 0 ≤ π.Dsc l g ∧ π.Dsc l g ≤ δ * K) (g₀ : Φ) (j : ℕ) (ω : Φ) :
    ∑ g, sig π l g₀ g * w0 hH T dep lamx ε₁ K l g j * comp π l g j ω ≤
      1 / Real.log 2 *
        (if (2 : ℝ) ^ (-((ca + ε₁ + (π.Cc + 1) * δ + Real.logb 2 (1 / lamx)) * K)) ≤
              MutualInfo.mass (sig π l g₀) (Xn π l g₀ (j + 1)) (2 * Xn π l g₀ j ω) ∧
            (2 : ℝ) ^ (-((ca + ε₁ + (π.Cc + 1) * δ + Real.logb 2 (1 / lamx)) * K)) ≤
              MutualInfo.mass (sig π l g₀) (Xn π l g₀ (j + 1)) (2 * Xn π l g₀ j ω + 1)
          then sig π l g₀ ω else 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hRHS0 : 0 ≤ 1 / Real.log 2 *
        (if (2 : ℝ) ^ (-((ca + ε₁ + (π.Cc + 1) * δ + Real.logb 2 (1 / lamx)) * K)) ≤
              MutualInfo.mass (sig π l g₀) (Xn π l g₀ (j + 1)) (2 * Xn π l g₀ j ω) ∧
            (2 : ℝ) ^ (-((ca + ε₁ + (π.Cc + 1) * δ + Real.logb 2 (1 / lamx)) * K)) ≤
              MutualInfo.mass (sig π l g₀) (Xn π l g₀ (j + 1)) (2 * Xn π l g₀ j ω + 1)
          then sig π l g₀ ω else 0) := by
    apply mul_nonneg (by positivity)
    split_ifs
    · exact sig_nonneg π l g₀ ω
    · exact le_rfl
  by_cases hex : ∃ g₁, 0 < sig π l g₀ g₁ * w0 hH T dep lamx ε₁ K l g₁ j * comp π l g₁ j ω
  swap
  · push_neg at hex
    exact le_trans (Finset.sum_nonpos fun g _ => hex g) hRHS0
  obtain ⟨g₁, hpos⟩ := hex
  have hσ1 : sig π l g₀ g₁ ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
  have hw1 : w0 hH T dep lamx ε₁ K l g₁ j ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
  have hc1 : comp π l g₁ j ω ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
  have h10 : π.hist l g₁ = π.hist l g₀ := by
    by_contra hne; exact hσ1 (sig_eq_zero hne)
  obtain ⟨hcnd, hr, -⟩ := w0_cases hH hw1
  have hs1 : π.selected l g₁ := hr.1.1
  have hωo : ω ∈ other π l g₁ j := by
    by_contra hno; apply hc1; unfold comp; rw [if_neg hno]
  have hg1o : g₁ ∈ other π l ω j := other_symm hs1 hωo
  have hωA : ω ∈ π.atom l g₁ := (Finset.mem_filter.1 hωo).1
  have hQω : Qc π l g₁ j ω = Qc π l g₁ j g₁ := (Finset.mem_filter.1 hωo).2.1
  have hsω : π.selected l ω := sel_of_mem hωA
  have hω1 : π.hist l ω = π.hist l g₁ := hist_of_mem hωA
  have hω0 : π.hist l ω = π.hist l g₀ := hω1.trans h10
  -- both horizontal children heavy at g₁, transported to ω
  have HP := heavy_pair hH hr.1 hr.2 hcnd.1 hcnd.2 (ha g₁ hs1) hK hca hε₁ hC hδ hl0 hl1
    (hD g₁).1 (hD g₁).2
  have eσ : sig π l g₁ = sig π l g₀ := sig_congr_hist h10
  have eX : Xn π l g₁ = Xn π l g₀ := Xn_congr (xN_congr_hist h10)
  have eXω : Xn π l g₁ j g₁ = Xn π l g₁ j ω :=
    Xn_eq_of_Qc hH (π.self_mem_atom l g₁ hs1) hωA (congrArg Prod.fst hQω.symm)
  rw [eXω, eσ, eX] at HP
  rw [if_pos HP]
  -- the masses
  set a := ∑ x ∈ other π l ω j, π.μ x with ha_def
  set b := ∑ x ∈ sameV π l ω j, π.μ x with hb_def
  set M := ∑ x ∈ Qat π l ω j, π.μ x with hM_def
  have hMab : M = b + a := Qat_split l ω j
  have ha0 : 0 < a := lt_of_lt_of_le (π.μ_pos g₁)
    (single_le_sum (fun x _ => (π.μ_pos x).le) hg1o)
  have hωV : ω ∈ sameV π l ω j := by
    unfold sameV; rw [mem_filter]; exact ⟨π.self_mem_atom l ω hsω, rfl, rfl⟩
  have hb0 : 0 < b := lt_of_lt_of_le (π.μ_pos ω)
    (single_le_sum (fun x _ => (π.μ_pos x).le) hωV)
  have hM0 : 0 < M := by rw [hMab]; linarith
  set p := a / M with hp_def
  have hp0 : 0 < p := div_pos ha0 hM0
  have hp1 : p < 1 := by rw [hp_def, div_lt_one hM0, hMab]; linarith
  set U := -Real.logb 2 p with hU_def
  have hU0 : 0 ≤ U := by
    have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hp0.le hp1.le
    rw [hU_def]; linarith
  have hhm := hm_pos π l g₀
  -- termwise bound
  have hterm : ∀ g, sig π l g₀ g * w0 hH T dep lamx ε₁ K l g j * comp π l g j ω ≤
      if g ∈ other π l ω j then sig π l g₀ g * U * (π.μ ω / b) else 0 := by
    intro g
    have hR0 : 0 ≤ (if g ∈ other π l ω j then sig π l g₀ g * U * (π.μ ω / b) else 0) := by
      split_ifs
      · exact mul_nonneg (mul_nonneg (sig_nonneg π l g₀ g) hU0)
          (div_nonneg (π.μ_pos ω).le hb0.le)
      · exact le_rfl
    by_cases hgo : ω ∈ other π l g j
    swap
    · have : comp π l g j ω = 0 := by unfold comp; rw [if_neg hgo]
      rw [this, mul_zero]; exact hR0
    by_cases hsg : π.selected l g
    swap
    · have : w0 hH T dep lamx ε₁ K l g j = 0 := by
        by_contra h0; exact hsg (w0_cases hH h0).2.1.1.1
      rw [this, mul_zero, zero_mul]; exact hR0
    have hgo' : g ∈ other π l ω j := other_symm hsg hgo
    rw [if_pos hgo']
    have hcomp : comp π l g j ω = π.μ ω / b := by
      unfold comp; rw [if_pos hgo, other_eq_sameV hgo]
    have hw : w0 hH T dep lamx ε₁ K l g j ≤ U := by
      refine w0_le hH hU0 fun _ => ?_
      rw [uInfo_eq, px_eq hH hsg, sameV_eq_other hsg hgo, Qat_eq_of_mem hgo]
    rw [hcomp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (sig_nonneg π l g₀ g)) (div_nonneg (π.μ_pos ω).le hb0.le)
  have hsum1 := Finset.sum_le_sum fun g (_ : g ∈ univ) => hterm g
  refine hsum1.trans ?_
  rw [← Finset.sum_filter]
  have e1 : (univ.filter fun g => g ∈ other π l ω j) = other π l ω j := by ext x; simp
  rw [e1, ← Finset.sum_mul, ← Finset.sum_mul]
  have e2 : ∑ g ∈ other π l ω j, sig π l g₀ g = a / hm π l g₀ := by
    rw [ha_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxA : x ∈ π.atom l ω := (Finset.mem_filter.1 hx).1
    exact sig_of_hist ((hist_of_mem hxA).trans hω0)
  rw [e2, sig_of_hist hω0]
  -- the factor p log(1/p) / (1 - p) ≤ 1/ln 2
  have hf := MutualInfo.secondFlag_factor hp0 hp1
  have h1p : 1 - p = b / M := by rw [hp_def, hMab]; field_simp; ring
  have hlog : Real.logb 2 (1 / p) = U := by
    rw [hU_def, one_div, Real.logb_inv]
  rw [hlog, h1p, hp_def] at hf
  have key : a * U / b ≤ 1 / Real.log 2 := by
    have e : a / M * U / (b / M) = a * U / b := by field_simp
    rw [← e]; exact hf
  have hμω := (π.μ_pos ω).le
  calc a / hm π l g₀ * U * (π.μ ω / b) = a * U / b * (π.μ ω / hm π l g₀) := by
        field_simp
    _ ≤ 1 / Real.log 2 * (π.μ ω / hm π l g₀) :=
        mul_le_mul_of_nonneg_right key (div_nonneg hμω hhm.le)

end Comp

/-! ## The origin density, over `Fin R` -/

theorem piSc_eq (δK : ℝ) (R h : ℕ) : MutualInfo.piSc δK R h = Rectangles.prD δK R h := rfl

theorem Zsc_eq' (δK : ℝ) (R : ℕ) : MutualInfo.Zsc δK R = Rectangles.Zsc δK R := rfl

theorem sum_fin_eq_range {R : ℕ} (F : Fin R → ℝ) :
    ∑ s : Fin R, F s = ∑ h ∈ range R, (if hh : h < R then F ⟨h, hh⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun h => if hh : h < R then F ⟨h, hh⟩ else 0) R]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dif_pos s.isLt]

theorem origin_density_fin {δK : ℝ} (hδK : 0 < δK) {R : ℕ} (hR : 0 < R) {Cc u : ℝ}
    (hC : 0 < Cc) (hu : 0 ≤ u) (cnt : Fin R → Prop)
    (hcnt : ∀ s, cnt s → u ≤ Cc * Rectangles.Dh δK s) :
    ∑ s : Fin R, Rectangles.prD δK R s * (if cnt s then u else 0) ≤ 2 * Cc / Rectangles.Zsc δK R := by
  rw [sum_fin_eq_range]
  have h := MutualInfo.origin_density hδK hR hC hu (fun h => ∃ hh : h < R, cnt ⟨h, hh⟩)
    (fun h ⟨hh, hc⟩ => hcnt ⟨h, hh⟩ hc)
  rw [Zsc_eq'] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun h hh => ?_
  have hlt : h < R := Finset.mem_range.1 hh
  rw [dif_pos hlt, piSc_eq]
  congr 1
  by_cases hc : cnt ⟨h, hlt⟩
  · rw [if_pos hc, if_pos ⟨hlt, hc⟩]
  · rw [if_neg hc, if_neg (fun ⟨_, h'⟩ => hc h')]

theorem sum_prD_fin {δK : ℝ} (hδK : 0 < δK) {R : ℕ} (hR : 1 ≤ R) :
    ∑ s : Fin R, Rectangles.prD δK R s = 1 := by
  rw [sum_fin_eq_range]
  rw [← Rectangles.sum_prD hδK hR]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [dif_pos (Finset.mem_range.1 hh)]

/-! ## Main positions are decided by the angle prefix -/

section Main

variable {π : Proc N Φ C} (hH : π.Hyp) {T : Segments.FlagTree Φ} {θs : ℝ} {dep : C → ℕ}
  {ky : C → ℤ} (hL : Link π T θs dep ky)

include hL in
theorem Icell_iff (c : C) (t : ℝ) :
    t ∈ π.Icell c ↔ ⌊(t - θs) / 2 * 2 ^ dep c⌋ = ky c := by
  rw [Proc.Icell, Set.mem_Ico, hL.sc_eq, hL.wc_eq, Int.floor_eq_iff]
  have h0 : (0 : ℝ) < 2 ^ dep c := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ two_pos]
      have : 2 * (ky c : ℝ) / 2 ^ dep c ≤ t - θs := by linarith
      rw [div_le_iff₀ h0] at this; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ two_pos]
      have : t - θs < 2 * ((ky c : ℝ) + 1) / 2 ^ dep c := by
        have e : 2 * ((ky c : ℝ) + 1) / 2 ^ dep c = 2 * (ky c : ℝ) / 2 ^ dep c + 2 / 2 ^ dep c := by
          ring
        rw [e]; linarith
      rw [lt_div_iff₀ h0] at this; linarith
  · rintro ⟨h1, h2⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ two_pos] at h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ two_pos] at h2
    constructor
    · have : 2 * (ky c : ℝ) / 2 ^ dep c ≤ t - θs := by rw [div_le_iff₀ h0]; linarith
      linarith
    · have : t - θs < 2 * (ky c : ℝ) / 2 ^ dep c + 2 / 2 ^ dep c := by
        rw [← add_div, lt_div_iff₀ h0]; linarith
      linarith

include hL in
theorem key_eq_dcell (l : ℕ) (g₀ x : Φ) (i : ℕ) :
    T.key (dep (c0 π l g₀) + i) x =
      Covariance.dcell i (sN π l g₀ x) + 2 ^ i * ky (c0 π l g₀) := by
  rw [hL.key_eq]
  unfold Covariance.dcell sN
  rw [hL.sc_eq, hL.wc_eq]
  have h0 : (0 : ℝ) < 2 ^ dep (c0 π l g₀) := by positivity
  have e : (2 : ℝ) ^ i * ((π.S x - (θs + 2 * (ky (c0 π l g₀) : ℝ) / 2 ^ dep (c0 π l g₀))) /
      (2 / 2 ^ dep (c0 π l g₀))) =
      (π.S x - θs) / 2 * 2 ^ (dep (c0 π l g₀) + i) - ((2 ^ i * ky (c0 π l g₀) : ℤ) : ℝ) := by
    push_cast
    rw [pow_add]
    field_simp
    ring
  rw [e, Int.floor_sub_intCast]
  ring

include hH hL in
theorem sN_mem {l : ℕ} {g₀ x : Φ} (hx : π.hist l x = π.hist l g₀) :
    0 ≤ sN π l g₀ x ∧ sN π l g₀ x < 1 := by
  have hm := hH.mem_cell l x
  have hc : π.cell l (π.S x) = c0 π l g₀ := by
    have := congrArg Prod.fst hx
    rw [Proc.hist_fst, Proc.hist_fst] at this
    unfold c0; rw [Proc.hist_fst]; exact this
  rw [hc, Proc.Icell, Set.mem_Ico] at hm
  have hw := hH.wc_pos (c0 π l g₀)
  unfold sN
  constructor
  · exact div_nonneg (by linarith) hw.le
  · rw [div_lt_one hw]; linarith

include hH hL in
theorem nE_eq_of_key {l : ℕ} {g g' : Φ} (hh : π.hist l g = π.hist l g')
    (hk : T.key (dep (π.cOf l g)) g' = T.key (dep (π.cOf l g)) g) :
    nE π l g' dep = nE π l g dep := by
  have hS : π.S g ∈ π.Icell (π.cOf l g) := hH.mem_cell (l + 1) g
  rw [Icell_iff hL, ← hL.key_eq] at hS
  have hS' : π.S g' ∈ π.Icell (π.cOf l g) := by
    rw [Icell_iff hL, ← hL.key_eq, hk]; exact hS
  have hc : π.cOf l g' = π.cOf l g := (Proc.cell_eq_iff_mem hH (l + 1) g g').2 hS'
  unfold nE c0
  rw [hc, hh]

include hH hL in
theorem mainR_congr {l : ℕ} {g₀ g g' : Φ} (h1 : π.hist l g = π.hist l g₀)
    (h2 : π.hist l g' = π.hist l g₀) {i : ℕ} (hS : Sn π l g₀ i g = Sn π l g₀ i g') (lam0 : ℝ) :
    mainR π T dep lam0 l g i ↔ mainR π T dep lam0 l g' i := by
  have hd : Covariance.dcell i (sN π l g₀ g) = Covariance.dcell i (sN π l g₀ g') :=
    ccell_inj (sN_mem hH hL h1) (sN_mem hH hL h2) hS
  have hk : T.key (dep (c0 π l g₀) + i) g = T.key (dep (c0 π l g₀) + i) g' := by
    rw [key_eq_dcell hL, key_eq_dcell hL, hd]
  have hd1 : d0 π l g dep = dep (c0 π l g₀) := by unfold d0 c0; rw [h1]
  have hd2 : d0 π l g' dep = dep (c0 π l g₀) := by unfold d0 c0; rw [h2]
  have hsb : T.sb (dep (c0 π l g₀) + i) g = T.sb (dep (c0 π l g₀) + i) g' :=
    T.sb_congr hk
  -- the end of the segment
  have hdl : ∀ x, π.hist l x = π.hist l g₀ →
      dep (c0 π l g₀) + nE π l x dep = dep (π.cOf l x) := by
    intro x hx
    have h0 : c0 π l x = c0 π l g₀ := by unfold c0; rw [hx]
    have hle : dep (c0 π l x) ≤ dep (π.cOf l x) := hL.dep_le l x
    have e : nE π l x dep = dep (π.cOf l x) - dep (c0 π l x) := rfl
    rw [e, ← h0]; omega
  have hne1 : ¬ i < nE π l g dep → nE π l g' dep = nE π l g dep := by
    intro hi
    apply nE_eq_of_key hH hL (h1.trans h2.symm)
    have hle : dep (π.cOf l g) ≤ dep (c0 π l g₀) + i := by rw [← hdl g h1]; omega
    exact T.key_eq_of_le hle hk.symm
  have hne2 : ¬ i < nE π l g' dep → nE π l g dep = nE π l g' dep := by
    intro hi
    apply nE_eq_of_key hH hL (h2.trans h1.symm)
    have hle : dep (π.cOf l g') ≤ dep (c0 π l g₀) + i := by rw [← hdl g' h2]; omega
    exact T.key_eq_of_le hle hk
  unfold mainR
  rw [hd1, hd2, hsb]
  constructor
  · rintro ⟨hi, hm⟩
    refine ⟨?_, hm⟩
    by_contra hi'
    have := hne2 hi'
    omega
  · rintro ⟨hi, hm⟩
    refine ⟨?_, hm⟩
    by_contra hi'
    have := hne1 hi'
    omega

/-- The main positions of the atom of `g₀`, as a predicate of the angle cell. -/
def mainS (π : Proc N Φ C) (T : Segments.FlagTree Φ) (dep : C → ℕ) (lam0 : ℝ) (l : ℕ) (g₀ : Φ)
    (i k : ℕ) : Prop :=
  ∃ g', π.hist l g' = π.hist l g₀ ∧ Sn π l g₀ i g' = k ∧ mainR π T dep lam0 l g' i

include hH hL in
theorem mainS_iff {l : ℕ} {g₀ g : Φ} (hg : π.hist l g = π.hist l g₀) (lam0 : ℝ) (i : ℕ) :
    mainS π T dep lam0 l g₀ i (Sn π l g₀ i g) ↔ mainR π T dep lam0 l g i := by
  constructor
  · rintro ⟨g', hg', hS, hm⟩
    exact (mainR_congr hH hL hg hg' hS.symm lam0).2 hm
  · intro hm
    exact ⟨g, hg, rfl, hm⟩

include hH hL in
theorem main_count {l : ℕ} {g₀ : Φ} (lam0 : ℝ) (Imax : ℕ) {K : ℝ}
    (hmain : ∀ g, (((range Imax).filter (mainR π T dep lam0 l g)).card : ℝ) ≤ K) (ω : Φ) :
    ∑ i ∈ range Imax, (if mainS π T dep lam0 l g₀ i (Sn π l g₀ i ω) then (1 : ℝ) else 0) ≤ K := by
  rw [Finset.sum_boole]
  set F := (range Imax).filter (fun i => mainS π T dep lam0 l g₀ i (Sn π l g₀ i ω)) with hF
  rcases F.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty, Nat.cast_zero]
    exact le_trans (Nat.cast_nonneg _) (hmain ω)
  set m := F.max' hne with hm
  have hmF : m ∈ F := F.max'_mem hne
  obtain ⟨g', hg', hS', hmain'⟩ := (Finset.mem_filter.1 hmF).2
  have hsub : F ⊆ (range Imax).filter (mainR π T dep lam0 l g') := by
    intro i hi
    have hiF := hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    obtain ⟨gi, hgi, hSi, hmi⟩ := hi.2
    have him : i ≤ m := F.le_max' i hiF
    have hanc := (dyadic_Sn π l g₀).anc i g' (m - i)
    have hanc' := (dyadic_Sn π l g₀).anc i ω (m - i)
    rw [Nat.add_sub_cancel' him] at hanc hanc'
    have hSg' : Sn π l g₀ i g' = Sn π l g₀ i gi := by
      rw [← hanc, hS', hanc', hSi]
    exact (mainR_congr hH hL hg' hgi hSg' lam0).2 hmi
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hmain g')

end Main

end Eq3_7
end Prop6_2
end Halving
