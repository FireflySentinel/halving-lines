module

public import Halving.Lemma6_3.Defs
public import Halving.Packing

/-!
# Lemma 6.3: the `𝒪`-leaves to which Lemma 5.5 is not applied

See the proof of Lemma 6.3 (`lem:heavyleaves`).
On the process of §6.1 (`Process.Proc`) we bound the `D`-weighted loss of the leaves of
information `> CD` (the event `𝒪`, `Proc.Over`) whose label is excluded in the proof of
Lemma 6.3:

* `small_classes_le`: labels of `σ_e`-probability below `2^{-2D}`.  Given the history, the end
  cell and the strip of segment `l+1`, the labels on `𝒪` are (centre, midline flag), with fewer
  than `2^D` centres (`card_over_records`), so they carry total conditional probability at most
  `2 · 2^D · 2^{-2D}`, and `D · 2 · 2^{-D} ≤ 2` (`LowerBound.mul_rpow_neg_le_one`).  Hence the loss is
  at most `2` per segment index.
* `near_midline_le`: labels indicating proximity to a midline.  On `𝒪` the truncated information
  of the last split is at least `(C - 1) D` (`over_near_le_bMid`), so the loss is at most
  `1/(C - 1)` times the expected (2.6) quantity of Lemma 2.6 (`lem:boundary`) on the near-midline
  levels, `bMid`.  The bound of this quantity by `K · E Σ_sel D` for the chosen shifts (the random
  choices) is the explicit hypothesis `hB`.
* `notgood_le`: the two together, the form of the hypothesis `hNG` of `eq6_8_seg`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Lemma6_3

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-! ### Transport along an atom -/

section Congr

variable (π : Proc N Φ C)

theorem centre_congr (prev : Fin N → C → List (SegRec N)) (l : ℕ) {h h' : C × List (SegRec N)}
    {c c' : C} {v v' : ℤ} {p : Fin N} (hg : π.Good h c v p) (hg' : π.Good h' c' v' p)
    (e1 : h = h') (e2 : c = c') (e3 : v = v') :
    π.centre prev l h c v p hg = π.centre prev l h' c' v' p hg' := by
  subst e1 e2 e3; rfl

theorem lmass_congr (prev : Fin N → C → List (SegRec N)) (l : ℕ) {h h' : C × List (SegRec N)}
    {c c' : C} {v v' : ℤ} {p : Fin N} (hg : π.Good h c v p) (hg' : π.Good h' c' v' p)
    (e1 : h = h') (e2 : c = c') (e3 : v = v') :
    π.lmass prev l h c v p hg = π.lmass prev l h' c' v' p hg' := by
  subst e1 e2 e3; rfl

variable {π}

/-- Membership in the atom of `σ_e`: same history, end cell and strip, selected. -/
theorem mem_atom_iff (l : ℕ) (g0 g : Φ) :
    g ∈ π.atom l g0 ↔
      (π.hist l g = π.hist l g0 ∧ π.cOf l g = π.cOf l g0 ∧ π.vOf l g = π.vOf l g0) ∧
        π.selected l g := by
  rw [π.mem_atom, π.model_obs, π.obs32_eq]

theorem atom_eq_of_mem {l : ℕ} {g0 g : Φ} (hg : g ∈ π.atom l g0) : π.atom l g = π.atom l g0 := by
  have h1 := ((π.mem_atom l g0 g).1 hg).1
  ext g'
  rw [π.mem_atom, π.mem_atom, h1]

theorem Dsc_eq_of_mem {l : ℕ} {g0 g : Φ} (hg : g ∈ π.atom l g0) : π.Dsc l g = π.Dsc l g0 := by
  have h1 := ((mem_atom_iff l g0 g).1 hg).1.1
  unfold Proc.Dsc
  rw [h1]

end Congr

/-! ### The records of `𝒪` in an atom: fewer than `2 · 2^D` -/

section Records

variable {π : Proc N Φ C}

/-- **The labels on `𝒪`** in the atom of `σ_e` of segment `l+1` (history, end cell, strip,
selection): the records of the flags of the atom whose leaf has information `> CD` number at
most `2 · 2^D` (fewer than `2^D` centres selected by the parents of the leaves, times the
midline flag). -/
theorem card_over_records (hH : π.Hyp) (hδ : 0 ≤ π.δK) (l : ℕ) (g0 : Φ) :
    ((((π.atom l g0).filter (fun g => Proc.Over hH l g)).image (π.recOf l)).card : ℝ) ≤
      2 * 2 ^ π.Dsc l g0 := by
  have hg0 := Proc.good_of_flag hH l g0
  have hD0 : 0 ≤ π.Dsc l g0 := π.Dsc_nonneg hδ l g0
  -- the tree of the atom (the same for every root point)
  let T0 := π.tree (π.RecF l) l (π.hist l g0) (π.cOf l g0) (π.vOf l g0) (π.P g0) hg0
  let D := π.scale l (π.hist l g0)
  let X := {q // q ∈ π.locSet (π.hist l g0) (π.cOf l g0) (π.vOf l g0)}
  have : Nonempty X := ⟨⟨π.P g0, hg0.1⟩⟩
  have hgq : ∀ q : X, π.Good (π.hist l g0) (π.cOf l g0) (π.vOf l g0) q.1 := fun q => ⟨q.2, hg0.2⟩
  have hmemP : ∀ g ∈ π.atom l g0, π.P g ∈ π.locSet (π.hist l g0) (π.cOf l g0) (π.vOf l g0) :=
    fun g hg => Proc.atom_sub_loc hH l g0 g hg
  let cenX : X → X := fun q => T0.cen D (T0.leafLevel D q - 1) (T0.cell (T0.leafLevel D q - 1) q)
  let SO : Finset X := univ.filter fun q => ∃ g ∈ π.atom l g0, Proc.Over hH l g ∧ π.P g = q.1
  -- the leaf mass of a flag of the atom in the tree of the atom
  have hlm : ∀ g (hg : g ∈ π.atom l g0), Proc.leafMass hH l g =
      T0.mass (T0.leafLevel D ⟨π.P g, hmemP g hg⟩) ⟨π.P g, hmemP g hg⟩ := by
    intro g hg
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := (mem_atom_iff l g0 g).1 hg
    rw [Proc.leafMass_eq, lmass_congr π _ l _ (hgq ⟨π.P g, hmemP g hg⟩) h1 h2 h3]
    rfl
  -- a leaf of `𝒪` is not the root
  have hlv : ∀ q ∈ SO, 1 ≤ T0.leafLevel D q := by
    intro q hq
    obtain ⟨g, hg, ho, hPq⟩ := (mem_filter.1 hq).2
    have hq' : q = ⟨π.P g, hmemP g hg⟩ := Subtype.ext hPq.symm
    subst hq'
    by_contra h0
    have h00 : T0.leafLevel D ⟨π.P g, hmemP g hg⟩ = 0 := by omega
    have hm1 : Proc.leafMass hH l g = 1 := by
      rw [hlm g hg, h00]; exact Proc.tree_mass_zero T0 _
    have hDg : π.Dsc l g = π.Dsc l g0 := Dsc_eq_of_mem hg
    have ha := ho.2.1
    have hb := ho.2.2
    rw [hm1, hDg] at ha hb
    rcases hD0.eq_or_lt with h | h
    · rw [← h] at hb; simp at hb
    · have : (2 : ℝ) ^ (-π.Dsc l g0) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      linarith
  -- every record of `𝒪` is a centre with a flag
  have hsub : ((π.atom l g0).filter (fun g => Proc.Over hH l g)).image (π.recOf l) ⊆
      ((SO.image cenX) ×ˢ (univ : Finset Bool)).image
        (fun a => π.recOver (π.hist l g0) (π.cOf l g0) (π.vOf l g0) (a.1.1, a.2)) := by
    intro r hr
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hr
    obtain ⟨hgA, ho⟩ := mem_filter.1 hg
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := (mem_atom_iff l g0 g).1 hgA
    let q : X := ⟨π.P g, hmemP g hgA⟩
    refine mem_image.2 ⟨(cenX q, π.farB l (π.hist l g) (π.cOf l g) (π.vOf l g)
      (Proc.leafDepth hH l g - 1) (π.P g)), mem_product.2 ⟨mem_image_of_mem _
        (mem_filter.2 ⟨mem_univ _, g, hgA, ho, rfl⟩), mem_univ _⟩, ?_⟩
    have hc : π.centre (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)
        (Proc.good_of_flag hH l g) = (cenX q).1 := by
      rw [centre_congr π _ l _ (hgq q) h1 h2 h3]
      rfl
    rw [Proc.recOf_over hH l g ho, hc]
    unfold Proc.recOver Proc.stripOf
    rw [h1, h2, h3]
  have hcen : ((SO.image cenX).card : ℝ) < 2 ^ D := Proc.card_centres_lt T0 D SO hlv
  have e1 : ((((π.atom l g0).filter (fun g => Proc.Over hH l g)).image (π.recOf l)).card : ℝ) ≤
      (((SO.image cenX) ×ˢ (univ : Finset Bool)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_image_le
  rw [card_product, card_univ, Fintype.card_bool] at e1
  push_cast at e1
  show _ ≤ 2 * 2 ^ D
  linarith

end Records

/-! ### Labels of small probability -/

section Small

variable {π : Proc N Φ C}

/-- **One atom**: the flags of the atom of `σ_e` of segment `l+1` lying on `𝒪` in a class of
`σ_e`-probability below `2^{-2D}`, weighted by `D`, carry at most twice the probability of the
atom. -/
theorem atom_small_le (hH : π.Hyp) (hδ : 0 ≤ π.δK) (l : ℕ) (g0 : Φ) :
    ∑ g ∈ π.atom l g0, π.μ g *
        (if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0)
      ≤ 2 * ∑ g ∈ π.atom l g0, π.μ g := by
  have hD0 : 0 ≤ π.Dsc l g0 := π.Dsc_nonneg hδ l g0
  have hA0 : 0 ≤ ∑ g ∈ π.atom l g0, π.μ g := sum_nonneg fun g _ => (π.μ_pos g).le
  -- the flags in question
  have e1 : ∑ g ∈ π.atom l g0, π.μ g *
        (if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0) =
      π.Dsc l g0 * ∑ g ∈ (π.atom l g0).filter (fun g => Proc.Over hH l g ∧
        classMass π l g < 2 ^ (-(2 * π.Dsc l g0))), π.μ g := by
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun g hg => ?_
    rw [Dsc_eq_of_mem hg]
    split_ifs <;> ring
  rw [e1]
  set Sm := (π.atom l g0).filter (fun g => Proc.Over hH l g ∧
    classMass π l g < 2 ^ (-(2 * π.Dsc l g0))) with hSm
  -- each class has probability below `2^{-2D}` times that of the atom
  have hfib : ∀ r ∈ Sm.image (π.recOf l), ∑ g ∈ Sm with π.recOf l g = r, π.μ g ≤
      2 ^ (-(2 * π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g := by
    intro r hr
    obtain ⟨g1, hg1, rfl⟩ := mem_image.1 hr
    obtain ⟨hg1A, -, hsm1⟩ := mem_filter.1 hg1
    have hApos : 0 < ∑ g ∈ π.atom l g0, π.μ g :=
      lt_of_lt_of_le (π.μ_pos g1) (single_le_sum (fun g _ => (π.μ_pos g).le) hg1A)
    have hcm : classMass π l g1 * ∑ g ∈ π.atom l g0, π.μ g = π.model.toFilt.am (3 * (l + 1)) g1 := by
      unfold classMass
      rw [atom_eq_of_mem hg1A, div_mul_cancel₀ _ hApos.ne']
    have hsub : Sm.filter (fun g => π.recOf l g = π.recOf l g1) ⊆
        univ.filter (fun g => π.obs (3 * (l + 1)) g = π.obs (3 * (l + 1)) g1) := by
      intro g hg
      obtain ⟨hgS, hr⟩ := mem_filter.1 hg
      have hgA := (mem_filter.1 hgS).1
      obtain ⟨⟨a1, a2, -⟩, -⟩ := (mem_atom_iff l g0 g).1 hgA
      obtain ⟨⟨b1, b2, -⟩, -⟩ := (mem_atom_iff l g0 g1).1 hg1A
      refine mem_filter.2 ⟨mem_univ _, (π.obs3_eq (l + 1) g g1).2 ?_⟩
      rw [π.hist_succ, π.hist_succ, a1, b1, a2, b2, hr]
    have ham : π.model.toFilt.am (3 * (l + 1)) g1 =
        ∑ g ∈ univ.filter (fun g => π.obs (3 * (l + 1)) g = π.obs (3 * (l + 1)) g1), π.μ g := rfl
    calc ∑ g ∈ Sm with π.recOf l g = π.recOf l g1, π.μ g
        ≤ ∑ g ∈ univ.filter (fun g => π.obs (3 * (l + 1)) g = π.obs (3 * (l + 1)) g1), π.μ g :=
          sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => (π.μ_pos g).le)
      _ = classMass π l g1 * ∑ g ∈ π.atom l g0, π.μ g := by rw [← ham, hcm]
      _ ≤ 2 ^ (-(2 * π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g :=
          mul_le_mul_of_nonneg_right hsm1.le hA0
  -- number of classes
  have hcard : ((Sm.image (π.recOf l)).card : ℝ) ≤ 2 * 2 ^ π.Dsc l g0 := by
    refine le_trans ?_ (card_over_records hH hδ l g0)
    have hSmsub : Sm ⊆ (π.atom l g0).filter (fun g => Proc.Over hH l g) := by
      intro g hg
      rw [hSm, mem_filter] at hg
      exact mem_filter.2 ⟨hg.1, hg.2.1⟩
    exact_mod_cast card_le_card (image_subset_image hSmsub)
  have hsum : ∑ g ∈ Sm, π.μ g ≤
      (Sm.image (π.recOf l)).card * (2 ^ (-(2 * π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g) := by
    rw [← sum_fiberwise_of_maps_to (fun g hg => mem_image_of_mem (π.recOf l) hg)]
    calc ∑ r ∈ Sm.image (π.recOf l), ∑ g ∈ Sm with π.recOf l g = r, π.μ g
        ≤ ∑ r ∈ Sm.image (π.recOf l), 2 ^ (-(2 * π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g :=
          sum_le_sum hfib
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hpow : (2 : ℝ) ^ π.Dsc l g0 * 2 ^ (-(2 * π.Dsc l g0)) = 2 ^ (-π.Dsc l g0) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hmr := LowerBound.mul_rpow_neg_le_one hD0
  have hp0 : (0 : ℝ) ≤ 2 ^ (-(2 * π.Dsc l g0)) := by positivity
  calc π.Dsc l g0 * ∑ g ∈ Sm, π.μ g
      ≤ π.Dsc l g0 * ((Sm.image (π.recOf l)).card *
          (2 ^ (-(2 * π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g)) :=
        mul_le_mul_of_nonneg_left hsum hD0
    _ ≤ π.Dsc l g0 * ((2 * 2 ^ π.Dsc l g0) *
          (2 ^ (-(2 * π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g)) := by
        apply mul_le_mul_of_nonneg_left _ hD0
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hp0 hA0)
    _ = 2 * (π.Dsc l g0 * 2 ^ (-π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g := by
        rw [← hpow]; ring
    _ ≤ 2 * 1 * ∑ g ∈ π.atom l g0, π.μ g := by
        apply mul_le_mul_of_nonneg_right _ hA0; linarith
    _ = 2 * ∑ g ∈ π.atom l g0, π.μ g := by ring

/-- **One segment index**: summing over the atoms. -/
theorem small_step_le (hH : π.Hyp) (hδ : 0 ≤ π.δK) (l : ℕ) :
    ∑ g, π.μ g *
        (if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0)
      ≤ 2 := by
  set F : Φ → ℝ := fun g =>
    if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0 with hF
  set Sel := univ.filter (fun g => π.selected l g) with hSel
  set k : Φ → Proc.Obs N C := π.obs (3 * l + 2) with hk
  have h0 : ∑ g, π.μ g * F g = ∑ g ∈ Sel, π.μ g * F g := by
    rw [hSel, sum_filter]
    refine sum_congr rfl fun g _ => ?_
    by_cases hs : π.selected l g
    · rw [ite_eq_left hs]
    · have : ¬ (Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g))) :=
        fun h => hs h.1.1
      rw [ite_eq_right hs, hF]
      simp only [ite_eq_right this, mul_zero]
  have hmaps : ∀ g ∈ Sel, k g ∈ Sel.image k := fun g hg => mem_image_of_mem k hg
  have key : ∀ a ∈ Sel.image k, ∑ g ∈ Sel with k g = a, π.μ g * F g ≤
      2 * ∑ g ∈ Sel with k g = a, π.μ g := by
    intro a ha
    obtain ⟨g0, -, rfl⟩ := mem_image.1 ha
    have e : Sel.filter (fun g => k g = k g0) = π.atom l g0 := by
      ext g
      rw [mem_filter, π.mem_atom, π.model_obs, hSel, mem_filter, hk]
      simp only [mem_univ, true_and]
      tauto
    rw [e]
    exact atom_small_le hH hδ l g0
  calc ∑ g, π.μ g * F g = ∑ g ∈ Sel, π.μ g * F g := h0
    _ = ∑ a ∈ Sel.image k, ∑ g ∈ Sel with k g = a, π.μ g * F g :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ a ∈ Sel.image k, 2 * ∑ g ∈ Sel with k g = a, π.μ g := sum_le_sum key
    _ = 2 * ∑ g ∈ Sel, π.μ g := by rw [← mul_sum, sum_fiberwise_of_maps_to hmaps]
    _ ≤ 2 * ∑ g, π.μ g := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun g _ _ => (π.μ_pos g).le)
    _ = 2 := by rw [π.μ_sum, mul_one]

/-- **Labels of small probability** (proof of Lemma 6.3): the `D`-weighted probability of the
leaves of `𝒪` whose class (centre, midline flag) has `σ_e`-probability below `2^{-2D}` is at most
`2` per segment index. -/
theorem small_classes_le (hH : π.Hyp) (hδ : 0 ≤ π.δK) (n : ℕ) :
    ∑ g, π.μ g * ∑ l ∈ range n,
        (if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0)
      ≤ 2 * n := by
  simp_rw [mul_sum]
  rw [sum_comm]
  calc ∑ l ∈ range n, ∑ g, π.μ g *
        (if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0)
      ≤ ∑ l ∈ range n, (2 : ℝ) := sum_le_sum fun l _ => small_step_le hH hδ l
    _ = 2 * n := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end Small

/-! ### Labels near a midline -/

section Near

variable (π : Proc N Φ C)

/-- `P` lies within `κ` times the sides of a midline of its depth-`j` cell in the tree of segment
`l+1` (the flag `farB` is false). -/
def NearMid (l : ℕ) (g : Φ) (j : ℕ) : Prop :=
  π.farB l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g) = false

variable {π}

/-- The information `log₂ (σ_e(Q_j(P)) / σ_e(Q_{j+1}(P)))` of the split at depth `j` along `P` in
the tree of segment `l+1`. -/
def splitInfo (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : ℝ :=
  -Real.logb 2 ((Proc.treeOf hH l g).mass (j + 1) (Proc.ptOf hH l g) /
    (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g))

/-- **The quantity of (2.6) on the near-midline levels** along `P` in the tree of segment `l+1`
(Lemma 2.6, `lem:boundary`): the split informations truncated at `C D`, summed over the levels
`j` above the leaf with `σ_e(Q_j(P)) ≥ 2^{-D}` at which `P` is within `κ` times the sides of a
midline of `Q_j(P)`, i.e. of a boundary of the child `Q_{j+1}(P)`. -/
def bMid (hH : π.Hyp) (l : ℕ) (g : Φ) : ℝ :=
  ∑ j ∈ range (Proc.leafDepth hH l g),
    if (2 : ℝ) ^ (-π.Dsc l g) ≤ (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g) ∧ NearMid π l g j
    then min (splitInfo hH l g j) (π.Cc * π.Dsc l g) else 0

theorem splitInfo_nonneg (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : 0 ≤ splitInfo hH l g j := by
  unfold splitInfo
  have h1 : (Proc.treeOf hH l g).mass (j + 1) (Proc.ptOf hH l g) ≤
      (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g) :=
    Rectangles.Tree.mass_anti (by omega) _
  have h0 := Rectangles.Tree.mass_nonneg (T := Proc.treeOf hH l g) (j + 1) (Proc.ptOf hH l g)
  rcases (Rectangles.Tree.mass_nonneg (T := Proc.treeOf hH l g) j (Proc.ptOf hH l g)).eq_or_lt
    with h | h
  · rw [← h, div_zero, Real.logb_zero, neg_zero]
  · have hle : (Proc.treeOf hH l g).mass (j + 1) (Proc.ptOf hH l g) /
        (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g) ≤ 1 := (div_le_one h).2 h1
    have := Real.logb_nonpos (b := 2) (by norm_num) (div_nonneg h0 h.le) hle
    linarith

theorem bMid_term_nonneg (hH : π.Hyp) (hδ : 0 ≤ π.δK) (hC : 0 ≤ π.Cc) (l : ℕ) (g : Φ)
    (j : ℕ) :
    0 ≤ (if (2 : ℝ) ^ (-π.Dsc l g) ≤ (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g) ∧
        NearMid π l g j then min (splitInfo hH l g j) (π.Cc * π.Dsc l g) else 0) := by
  split_ifs
  · exact le_min (splitInfo_nonneg hH l g j) (mul_nonneg hC (π.Dsc_nonneg hδ l g))
  · exact le_rfl

theorem bMid_nonneg (hH : π.Hyp) (hδ : 0 ≤ π.δK) (hC : 0 ≤ π.Cc) (l : ℕ) (g : Φ) :
    0 ≤ bMid hH l g :=
  sum_nonneg fun j _ => bMid_term_nonneg hH hδ hC l g j

/-- `σ_e` gives the point of a selected flag positive probability. -/
theorem sigmaE_pt_pos (hH : π.Hyp) (l : ℕ) (g : Φ) (hs : π.selected l g) :
    0 < (Proc.treeOf hH l g).σ (Proc.ptOf hH l g) := by
  rw [Proc.sigmaE_eq hH l g hs (Proc.ptOf hH l g)]
  apply div_pos
  · exact lt_of_lt_of_le (π.μ_pos g) (single_le_sum (f := π.μ) (fun g' _ => (π.μ_pos g').le)
      (mem_filter.2 ⟨Proc.self_mem_atom l g hs, rfl⟩))
  · exact lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun g' _ => (π.μ_pos g').le)
      (Proc.self_mem_atom l g hs))

/-- **On `𝒪` near a midline** (proof of Lemma 6.3, `LowerBound.last_step_info` on the process): the
truncated information of the last split is at least `(C - 1) D` and the last level is counted
in `bMid`. -/
theorem over_near_le_bMid (hH : π.Hyp) (hδ : 0 ≤ π.δK) (hC : 1 ≤ π.Cc) (l : ℕ) (g : Φ)
    (ho : Proc.Over hH l g) (hn : ¬ farLab (π.recOf l g).lab) :
    (π.Cc - 1) * π.Dsc l g ≤ bMid hH l g := by
  have hD0 : 0 ≤ π.Dsc l g := π.Dsc_nonneg hδ l g
  have hσx := sigmaE_pt_pos hH l g ho.1
  have hmτ : 0 < (Proc.treeOf hH l g).mass (Proc.leafDepth hH l g) (Proc.ptOf hH l g) :=
    lt_of_lt_of_le hσx (single_le_sum (fun y _ => (Proc.treeOf hH l g).nonneg y)
      (Rectangles.Tree.self_mem_node _ _))
  have hleaf : Proc.leafMass hH l g =
      (Proc.treeOf hH l g).mass (Proc.leafDepth hH l g) (Proc.ptOf hH l g) := rfl
  -- the leaf is not the root
  have hτ1 : 1 ≤ Proc.leafDepth hH l g := by
    by_contra h0
    have h00 : Proc.leafDepth hH l g = 0 := by omega
    have hm1 : Proc.leafMass hH l g = 1 := by
      rw [hleaf, h00]; exact Proc.tree_mass_zero _ _
    have ha := ho.2.1
    have hb := ho.2.2
    rw [hm1] at ha hb
    rcases hD0.eq_or_lt with h | h
    · rw [← h] at hb; simp at hb
    · have : (2 : ℝ) ^ (-π.Dsc l g) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      linarith
  -- the parent of the leaf is heavy
  have hpar : (2 : ℝ) ^ (-π.Dsc l g) <
      (Proc.treeOf hH l g).mass (Proc.leafDepth hH l g - 1) (Proc.ptOf hH l g) := by
    have hlt : Proc.leafDepth hH l g - 1 < (Proc.treeOf hH l g).leafLevel (π.Dsc l g)
        (Proc.ptOf hH l g) := by
      show Proc.leafDepth hH l g - 1 < Proc.leafDepth hH l g
      omega
    have hns := Rectangles.Tree.not_stops_of_lt hlt
    unfold Rectangles.Tree.Stops at hns
    rw [not_or, not_le] at hns
    exact hns.1
  -- `P` is near a midline of the parent
  have hnm : NearMid π l g (Proc.leafDepth hH l g - 1) := by
    rw [Proc.recOf_over hH l g ho] at hn
    have hn' : ¬ (π.farB l (π.hist l g) (π.cOf l g) (π.vOf l g) (Proc.leafDepth hH l g - 1)
        (π.P g) = true) := hn
    unfold NearMid
    simpa using hn'
  -- the last split carries information at least `(C - 1) D`
  have hinfo : (π.Cc - 1) * π.Dsc l g ≤ splitInfo hH l g (Proc.leafDepth hH l g - 1) := by
    unfold splitInfo
    rw [show Proc.leafDepth hH l g - 1 + 1 = Proc.leafDepth hH l g by omega]
    have hp0 : 0 < (Proc.treeOf hH l g).mass (Proc.leafDepth hH l g - 1) (Proc.ptOf hH l g) :=
      lt_trans (by positivity) hpar
    rw [Real.logb_div hmτ.ne' hp0.ne']
    have h1 : Real.logb 2 ((Proc.treeOf hH l g).mass (Proc.leafDepth hH l g) (Proc.ptOf hH l g))
        < -(π.Cc * π.Dsc l g) := by
      have hb := ho.2.2
      rw [hleaf] at hb
      have := Real.logb_lt_logb (b := 2) (by norm_num) hmτ hb
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have h2 : -π.Dsc l g < Real.logb 2
        ((Proc.treeOf hH l g).mass (Proc.leafDepth hH l g - 1) (Proc.ptOf hH l g)) := by
      have := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpar
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have e : (π.Cc - 1) * π.Dsc l g = π.Cc * π.Dsc l g - π.Dsc l g := by ring
    rw [e]
    linarith
  have hCD : (π.Cc - 1) * π.Dsc l g ≤ π.Cc * π.Dsc l g := by
    have e : (π.Cc - 1) * π.Dsc l g = π.Cc * π.Dsc l g - π.Dsc l g := by ring
    rw [e]; linarith
  have hmem : Proc.leafDepth hH l g - 1 ∈ range (Proc.leafDepth hH l g) := mem_range.2 (by omega)
  calc (π.Cc - 1) * π.Dsc l g
      ≤ min (splitInfo hH l g (Proc.leafDepth hH l g - 1)) (π.Cc * π.Dsc l g) := le_min hinfo hCD
    _ = (if (2 : ℝ) ^ (-π.Dsc l g) ≤ (Proc.treeOf hH l g).mass (Proc.leafDepth hH l g - 1)
          (Proc.ptOf hH l g) ∧ NearMid π l g (Proc.leafDepth hH l g - 1)
        then min (splitInfo hH l g (Proc.leafDepth hH l g - 1)) (π.Cc * π.Dsc l g) else 0) := by
        rw [ite_eq_left ⟨hpar.le, hnm⟩]
    _ ≤ bMid hH l g :=
        single_le_sum (fun j _ => bMid_term_nonneg hH hδ (by linarith) l g j) hmem

/-- **Labels near a midline** (proof of Lemma 6.3): with the bound `hB` of the expected (2.6)
quantity on the near-midline levels of the selected segments by `K · E Σ_sel D` (the random
choices: the shift chosen in every segment, Lemma 2.6), the `D`-weighted probability of the leaves of `𝒪`
whose label indicates proximity to a midline is at most `K/(C - 1) · E Σ_sel D`. -/
theorem near_midline_le (hH : π.Hyp) (hδ : 0 ≤ π.δK) (hC : 1 < π.Cc) (n : ℕ) (K : ℝ)
    (hB : ∑ g, π.μ g * ∑ l ∈ range n, (if π.selected l g then bMid hH l g else 0) ≤
      K * Packing.Dsel π n) :
    ∑ g, π.μ g * ∑ l ∈ range n,
        (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0)
      ≤ (K / (π.Cc - 1)) * Packing.Dsel π n := by
  have hC1 : 0 < π.Cc - 1 := by linarith
  have hpt : ∀ g l, (π.Cc - 1) *
      (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0) ≤
        (if π.selected l g then bMid hH l g else 0) := by
    intro g l
    by_cases h : Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab
    · rw [ite_eq_left h, ite_eq_left h.1.1]
      exact over_near_le_bMid hH hδ hC.le l g h.1 h.2
    · rw [ite_eq_right h, mul_zero]
      split_ifs
      · exact bMid_nonneg hH hδ (by linarith) l g
      · exact le_rfl
  have hmain : (π.Cc - 1) * ∑ g, π.μ g * ∑ l ∈ range n,
      (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0) ≤
        K * Packing.Dsel π n := by
    refine le_trans ?_ hB
    rw [mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [mul_left_comm, mul_sum]
    apply mul_le_mul_of_nonneg_left _ (π.μ_pos g).le
    exact sum_le_sum fun l _ => hpt g l
  rw [div_mul_eq_mul_div, le_div_iff₀ hC1]
  linarith

end Near

/-! ### The `𝒪`-leaves to which Lemma 5.5 is not applied -/

section NotGood

variable {π : Proc N Φ C}

/-- **The `D`-weighted loss of the `𝒪`-leaves excluded in the proof of Lemma 6.3** (labels near a
midline, or of `σ_e`-probability below `2^{-2D}`): at most `2 n + K/(C - 1) · E Σ_sel D`, with
the hypothesis `hB` of `near_midline_le` (the random choices). -/
theorem notgood_le (hH : π.Hyp) (hδ : 0 ≤ π.δK) (hC : 1 < π.Cc) (n : ℕ) (K : ℝ)
    (hB : ∑ g, π.μ g * ∑ l ∈ range n, (if π.selected l g then bMid hH l g else 0) ≤
      K * Packing.Dsel π n) :
    ∑ g, π.μ g * ∑ l ∈ range n,
        (if Proc.Over hH l g ∧ ¬ (farLab (π.recOf l g).lab ∧
          (2 : ℝ) ^ (-(2 * π.Dsc l g)) ≤ classMass π l g) then π.Dsc l g else 0)
      ≤ 2 * n + (K / (π.Cc - 1)) * Packing.Dsel π n := by
  have h1 := small_classes_le hH hδ n
  have h2 := near_midline_le hH hδ hC n K hB
  have hpt : ∀ g l,
      (if Proc.Over hH l g ∧ ¬ (farLab (π.recOf l g).lab ∧
          (2 : ℝ) ^ (-(2 * π.Dsc l g)) ≤ classMass π l g) then π.Dsc l g else 0) ≤
        (if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0) +
        (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0) := by
    intro g l
    have hD0 := π.Dsc_nonneg hδ l g
    by_cases h : Proc.Over hH l g ∧ ¬ (farLab (π.recOf l g).lab ∧
        (2 : ℝ) ^ (-(2 * π.Dsc l g)) ≤ classMass π l g)
    · rw [ite_eq_left h]
      by_cases hf : farLab (π.recOf l g).lab
      · have hs : classMass π l g < 2 ^ (-(2 * π.Dsc l g)) := by
          by_contra hc; exact h.2 ⟨hf, not_lt.1 hc⟩
        rw [ite_eq_left ⟨h.1, hs⟩]
        split_ifs <;> linarith
      · rw [ite_eq_left (show Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab from ⟨h.1, hf⟩)]
        split_ifs <;> linarith
    · rw [ite_eq_right h]
      split_ifs <;> linarith
  calc ∑ g, π.μ g * ∑ l ∈ range n,
        (if Proc.Over hH l g ∧ ¬ (farLab (π.recOf l g).lab ∧
          (2 : ℝ) ^ (-(2 * π.Dsc l g)) ≤ classMass π l g) then π.Dsc l g else 0)
      ≤ ∑ g, π.μ g * ∑ l ∈ range n,
        ((if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0) +
        (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0)) :=
        sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun l _ => hpt g l) (π.μ_pos g).le
    _ = ∑ g, π.μ g * ∑ l ∈ range n,
          (if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0) +
        ∑ g, π.μ g * ∑ l ∈ range n,
          (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun g _ => ?_
        rw [sum_add_distrib, mul_add]
    _ ≤ 2 * n + (K / (π.Cc - 1)) * Packing.Dsel π n := add_le_add h1 h2

end NotGood

end Lemma6_3
end Halving
