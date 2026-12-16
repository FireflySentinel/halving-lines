module

public import Halving.Prop6_2.Defs

/-!
# Proposition 6.2: the end-of-segment bound (counterpart of (6.7)), and monotonicity of `f_i(j)`

The end-of-segment bound (proof of Proposition 6.2, counterpart of (6.7)) on the concrete segment-start law `sig`, and the elementary properties of
`fseq` used in the proof of Proposition 3.1 (nondecreasing in `i`, nonnegative).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace HorizInfo

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-! ### Elementary facts on `σ` -/

section SigFacts

variable (π : Proc N Φ C) (l : ℕ) (g : Φ)

theorem hm_pos : 0 < hm π l g := by
  unfold hm
  exact lt_of_lt_of_le (π.μ_pos g)
    (Finset.single_le_sum (fun g' _ => (π.μ_pos g').le) (by simp))

theorem sig_nonneg (g' : Φ) : 0 ≤ sig π l g g' := by
  unfold sig
  split_ifs
  · exact div_nonneg (π.μ_pos g').le (hm_pos π l g).le
  · exact le_refl 0

theorem sig_self_pos : 0 < sig π l g g := by
  unfold sig
  rw [if_pos rfl]
  exact div_pos (π.μ_pos g) (hm_pos π l g)

theorem sum_sig : ∑ g', sig π l g g' = 1 := by
  unfold sig
  rw [← Finset.sum_filter, ← Finset.sum_div]
  exact div_self (hm_pos π l g).ne'

theorem mass_sig_le_one (E : Set Φ) : Covariance.mass (sig π l g) E ≤ 1 := by
  calc Covariance.mass (sig π l g) E ≤ Covariance.mass (sig π l g) Set.univ :=
        Covariance.mass_mono (sig_nonneg π l g) (Set.subset_univ E)
    _ = 1 := by
        unfold Covariance.mass
        simp only [Set.indicator_univ]
        exact sum_sig π l g

end SigFacts

/-- `F_i(j)` is nested in `i`. -/
theorem Fev_anti {Ω : Type*} (s x y : Ω → ℝ) (θW : ℝ) (c j : ℕ) {i i' : ℕ} (h : i ≤ i')
    (f : Ω) : Covariance.Fev s x y θW c j i' f ⊆ Covariance.Fev s x y θW c j i f := by
  rintro ω ⟨⟨hx, hs⟩, hw⟩
  refine ⟨⟨hx, Covariance.dcell_mono h hs⟩, ?_⟩
  have hℓ : (0 : ℝ) < 2 ^ ((c : ℤ) - i' - j) := by positivity
  have hw' : Covariance.gcell θW (2 ^ ((c : ℤ) - i' - j)) (Covariance.Wfun s x y j ω) =
      Covariance.gcell θW (2 ^ ((c : ℤ) - i' - j)) (Covariance.Wfun s x y j f) := hw
  have := Covariance.gcell_mono hℓ hw' (i' - i)
  have e : (2 : ℝ) ^ (i' - i) * 2 ^ ((c : ℤ) - i' - j) = 2 ^ ((c : ℤ) - i - j) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    rw [Nat.cast_sub h]
    ring
  show Covariance.gcell θW (2 ^ ((c : ℤ) - i - j)) (Covariance.Wfun s x y j ω) =
    Covariance.gcell θW (2 ^ ((c : ℤ) - i - j)) (Covariance.Wfun s x y j f)
  rw [← e]
  exact this

/-- `f_i(j)` is nondecreasing in `i` (`F_i(j)` is nested). -/
theorem fseq_mono (π : Proc N Φ C) (l : ℕ) (g : Φ) (θWj : ℝ) (c j : ℕ) {i i' : ℕ}
    (hii' : i ≤ i') : fseq π l g θWj c j i ≤ fseq π l g θWj c j i' := by
  unfold fseq Covariance.fval
  have hsub := Fev_anti (sN π l g) (xN π l g) (yN π l g) θWj c j hii' g
  have hpos : 0 < Covariance.mass (sig π l g)
      (Covariance.Fev (sN π l g) (xN π l g) (yN π l g) θWj c j i' g) :=
    Covariance.mass_pos_of_mem (sig_nonneg π l g) (Covariance.mem_Fev_self θWj c j i')
      (sig_self_pos π l g).ne'
  have hle := Covariance.mass_mono (sig_nonneg π l g) hsub
  have := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos (lt_of_lt_of_le hpos hle)).2 hle
  linarith

/-- `f_i(j) ≥ 0`. -/
theorem fseq_nonneg (π : Proc N Φ C) (l : ℕ) (g : Φ) (θWj : ℝ) (c j i : ℕ) :
    0 ≤ fseq π l g θWj c j i := by
  unfold fseq Covariance.fval
  have h1 := mass_sig_le_one π l g (Covariance.Fev (sN π l g) (xN π l g) (yN π l g) θWj c j i g)
  have h0 := Covariance.mass_nonneg (sig_nonneg π l g)
    (Covariance.Fev (sN π l g) (xN π l g) (yN π l g) θWj c j i g)
  have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) h0 h1
  linarith

/-- On the end cell of segment `l+1` of `g`, the normalised slope has the dyadic cell of relative
depth `n` given by the indices of the end and start cells. -/
theorem dcell_sN_end (π : Proc N Φ C) {T : Segments.FlagTree Φ} {θs : ℝ} {dep : C → ℕ}
    {ky : C → ℤ} (hL : Link π T θs dep ky) (l : ℕ) (g : Φ) {t : ℝ}
    (ht : t ∈ π.Icell (π.cOf l g)) :
    Covariance.dcell (nE π l g dep) ((t - π.sc (c0 π l g)) / π.wc (c0 π l g)) =
      ky (π.cOf l g) - 2 ^ (nE π l g dep) * ky (c0 π l g) := by
  have hd : dep (c0 π l g) ≤ dep (π.cOf l g) := hL.dep_le l g
  have hn : dep (π.cOf l g) = nE π l g dep + dep (c0 π l g) := by unfold nE; omega
  unfold Covariance.dcell
  rw [Int.floor_eq_iff]
  rw [Proc.Icell, Set.mem_Ico, hL.sc_eq, hL.wc_eq] at ht
  rw [hL.sc_eq, hL.wc_eq]
  have h0 : (0 : ℝ) < 2 ^ dep (c0 π l g) := by positivity
  have hn0 : (0 : ℝ) < 2 ^ nE π l g dep := by positivity
  have h1 : (2 : ℝ) ^ dep (π.cOf l g) = 2 ^ nE π l g dep * 2 ^ dep (c0 π l g) := by
    rw [hn, pow_add]
  rw [h1] at ht
  push_cast
  have key : (2 : ℝ) ^ nE π l g dep * ((t - (θs + 2 * (ky (c0 π l g) : ℝ) / 2 ^ dep (c0 π l g))) /
      (2 / 2 ^ dep (c0 π l g))) =
      (2 ^ nE π l g dep * 2 ^ dep (c0 π l g)) * (t - θs) / 2 -
        2 ^ nE π l g dep * (ky (c0 π l g) : ℝ) := by
    field_simp
    ring
  rw [key]
  obtain ⟨ha, hb⟩ := ht
  have P0 : (0 : ℝ) < 2 ^ nE π l g dep * 2 ^ dep (c0 π l g) := by positivity
  constructor
  · have h2 : 2 * (ky (π.cOf l g) : ℝ) / (2 ^ nE π l g dep * 2 ^ dep (c0 π l g)) ≤ t - θs := by
      linarith
    rw [div_le_iff₀ P0] at h2
    linarith
  · have h2 : t - θs < 2 * (ky (π.cOf l g) : ℝ) / (2 ^ nE π l g dep * 2 ^ dep (c0 π l g)) +
        2 / (2 ^ nE π l g dep * 2 ^ dep (c0 π l g)) := by
      linarith
    rw [← add_div, lt_div_iff₀ P0] at h2
    linarith

/-- **The end-of-segment bound** (proof of Proposition 6.2, counterpart of (6.7)).  On a regular
leaf, at a level `j` below the leaf, when the third exclusion (6.6) is not made (`b_e ≤ a_l + ε₁ K`) and the `W_j`-cell of `P` is not small in the
horizontal child of `Q_j(P)`: `f_n(j) ≤ a_l + 2 ε₁ K + C D`. -/
theorem fseq_end_le (π : Proc N Φ C) (hH : π.Hyp) (T : Segments.FlagTree Φ) {θs : ℝ}
    {dep : C → ℕ} {ky : C → ℤ} (hL : Link π T θs dep ky) {l : ℕ} {g : Φ} {j : ℕ}
    (θWj : ℝ) {c : ℕ} {ε₁ K : ℝ}
    (hreg : Proc.Regular hH l g) (hj : j < Proc.leafDepth hH l g)
    (h3 : ¬ BeBig π T dep ε₁ K l g) (h4 : ¬ WSmall π dep θWj c ε₁ K l g j) :
    fseq π l g θWj c j (nE π l g dep) ≤
      aSeg π T dep l g + 2 * ε₁ * K + π.Cc * π.Dsc l g := by
  have hs : π.selected l g := hreg.1
  have hgA : g ∈ π.atom l g := π.self_mem_atom l g hs
  have hZ : 0 < ∑ x ∈ π.atom l g, π.μ x :=
    lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun x _ => (π.μ_pos x).le) hgA)
  have hhm : 0 < hm π l g := hm_pos π l g
  -- the atom
  have hmemA : ∀ g' ∈ π.atom l g, π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
      π.vOf l g' = π.vOf l g ∧ π.selected l g' := by
    intro g' hg'
    obtain ⟨h1, h2⟩ := (π.mem_atom l g g').1 hg'
    obtain ⟨a1, a2, a3⟩ := (π.obs32_eq l g' g).1 h1
    exact ⟨a1, a2, a3, h2⟩
  have hsigA : ∀ g' ∈ π.atom l g, sig π l g g' = π.μ g' / hm π l g := by
    intro g' hg'
    unfold sig
    rw [if_pos (hmemA g' hg').1]
  -- the third exclusion (6.6) is not made: the label has σ-mass at least 2^{-(a + ε₁ K)}
  have hE : sigEl π l g ≤ (∑ x ∈ π.atom l g, π.μ x) / hm π l g := by
    unfold sigEl
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := π.atom l g) ?_ ?_) (le_of_eq ?_)
    · intro g' hg'
      rw [Finset.mem_filter] at hg'
      obtain ⟨-, h1, h2, h3', h4'⟩ := hg'
      exact (π.mem_atom l g g').2 ⟨(π.obs32_eq l g' g).2 ⟨h1, h2, h3'⟩, h4'.2 hs⟩
    · intro g' _ _
      exact sig_nonneg π l g g'
    · rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun g' hg' => hsigA g' hg'
  have hBe : (2 : ℝ) ^ (-(aSeg π T dep l g + ε₁ * K)) ≤ sigEl π l g := by
    unfold BeBig at h3
    exact not_lt.1 h3
  -- the leaf: σ_e-mass at least 2^{-C D}
  have hleaf : Proc.leafMass hH l g * (∑ x ∈ π.atom l g, π.μ x) ≤
      ∑ g' ∈ (π.atom l g).filter (fun g' => Qc π l g (Proc.leafDepth hH l g) g' =
        Qc π l g (Proc.leafDepth hH l g) g), π.μ g' := by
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
      _ = ∑ g' ∈ (π.atom l g).filter (fun g' => Qc π l g (Proc.leafDepth hH l g) g' =
            Qc π l g (Proc.leafDepth hH l g) g), π.μ g' := (Finset.sum_filter _ _).symm
  -- the leaf lies in the horizontal child V of Q_j(P)
  have hLsub : (π.atom l g).filter (fun g' => Qc π l g (Proc.leafDepth hH l g) g' =
      Qc π l g (Proc.leafDepth hH l g) g) ⊆ sameV π l g j := by
    intro g' hg'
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
  have hLV : ∑ g' ∈ (π.atom l g).filter (fun g' => Qc π l g (Proc.leafDepth hH l g) g' =
      Qc π l g (Proc.leafDepth hH l g) g), π.μ g' ≤ ∑ g' ∈ sameV π l g j, π.μ g' :=
    Finset.sum_le_sum_of_subset_of_nonneg hLsub (fun x _ _ => (π.μ_pos x).le)
  have hreg3 : (2 : ℝ) ^ (-(π.Cc * π.Dsc l g)) ≤ Proc.leafMass hH l g := hreg.2.2
  -- the end-of-segment bound: the W_j-cell of P is not small in V
  have hW : (2 : ℝ) ^ (-(ε₁ * K)) * ∑ g' ∈ sameV π l g j, π.μ g' ≤
      ∑ g' ∈ (sameV π l g j).filter (fun g' =>
        gc θWj ((c : ℤ) - nE π l g dep - j) (Wv π l g j g') =
          gc θWj ((c : ℤ) - nE π l g dep - j) (Wv π l g j g)), π.μ g' := by
    unfold WSmall at h4
    exact not_lt.1 h4
  -- {e} ∩ V ∩ W ⊆ F_n(j)
  have hsubF : ∀ g' ∈ (sameV π l g j).filter (fun g' =>
      gc θWj ((c : ℤ) - nE π l g dep - j) (Wv π l g j g') =
        gc θWj ((c : ℤ) - nE π l g dep - j) (Wv π l g j g)),
      g' ∈ Covariance.Fev (sN π l g) (xN π l g) (yN π l g) θWj c j (nE π l g dep) g := by
    intro g' hg'
    rw [Finset.mem_filter] at hg'
    obtain ⟨hV, hgc⟩ := hg'
    unfold sameV at hV
    rw [Finset.mem_filter] at hV
    obtain ⟨hA', hQ, -⟩ := hV
    refine ⟨⟨?_, ?_⟩, hgc⟩
    · have hx1 := congrArg Prod.fst hQ
      simp only [Qc, Proc.cellAt, Rectangles.dyadicCell] at hx1
      show Covariance.dcell j (xN π l g g') = Covariance.dcell j (xN π l g g)
      unfold Covariance.dcell xN
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact hx1
    · have hcg' : π.cOf l g' = π.cOf l g := (hmemA g' hA').2.1
      have hS' : π.S g' ∈ π.Icell (π.cOf l g) := by
        rw [← hcg']; exact hH.mem_cell (l + 1) g'
      have hS : π.S g ∈ π.Icell (π.cOf l g) := hH.mem_cell (l + 1) g
      show Covariance.dcell (nE π l g dep) ((π.S g' - π.sc (c0 π l g)) / π.wc (c0 π l g)) =
        Covariance.dcell (nE π l g dep) ((π.S g - π.sc (c0 π l g)) / π.wc (c0 π l g))
      rw [dcell_sN_end π hL l g hS', dcell_sN_end π hL l g hS]
  have hmassF : (∑ g' ∈ (sameV π l g j).filter (fun g' =>
      gc θWj ((c : ℤ) - nE π l g dep - j) (Wv π l g j g') =
        gc θWj ((c : ℤ) - nE π l g dep - j) (Wv π l g j g)), π.μ g') / hm π l g ≤
      Covariance.mass (sig π l g) (Covariance.Fev (sN π l g) (xN π l g) (yN π l g) θWj c j
        (nE π l g dep) g) := by
    unfold Covariance.mass
    rw [Finset.sum_div]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun g' hg' => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => Set.indicator_nonneg (fun y _ => sig_nonneg π l g y) x))
    rw [Set.indicator_of_mem (hsubF g' hg')]
    have hA' : g' ∈ π.atom l g := by
      have h1 := (Finset.mem_filter.1 hg').1
      unfold sameV at h1
      exact (Finset.mem_filter.1 h1).1
    exact (hsigA g' hA').symm
  -- the chain of inequalities
  have hpow : (2 : ℝ) ^ (-(aSeg π T dep l g + 2 * ε₁ * K + π.Cc * π.Dsc l g)) =
      (2 : ℝ) ^ (-(ε₁ * K)) * (2 : ℝ) ^ (-(π.Cc * π.Dsc l g)) *
        (2 : ℝ) ^ (-(aSeg π T dep l g + ε₁ * K)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    ring
  have hX : (0 : ℝ) < (2 : ℝ) ^ (-(ε₁ * K)) := Real.rpow_pos_of_pos two_pos _
  have hY : (0 : ℝ) < (2 : ℝ) ^ (-(π.Cc * π.Dsc l g)) := Real.rpow_pos_of_pos two_pos _
  have hchain : (2 : ℝ) ^ (-(aSeg π T dep l g + 2 * ε₁ * K + π.Cc * π.Dsc l g)) ≤
      Covariance.mass (sig π l g) (Covariance.Fev (sN π l g) (xN π l g) (yN π l g) θWj c j
        (nE π l g dep) g) := by
    rw [hpow]
    have s1 : (2 : ℝ) ^ (-(aSeg π T dep l g + ε₁ * K)) ≤
        (∑ x ∈ π.atom l g, π.μ x) / hm π l g := hBe.trans hE
    have s2 : (2 : ℝ) ^ (-(π.Cc * π.Dsc l g)) * (∑ x ∈ π.atom l g, π.μ x) ≤
        ∑ g' ∈ sameV π l g j, π.μ g' :=
      le_trans (mul_le_mul_of_nonneg_right hreg3 hZ.le) (hleaf.trans hLV)
    calc (2 : ℝ) ^ (-(ε₁ * K)) * (2 : ℝ) ^ (-(π.Cc * π.Dsc l g)) *
          (2 : ℝ) ^ (-(aSeg π T dep l g + ε₁ * K))
        ≤ (2 : ℝ) ^ (-(ε₁ * K)) * (2 : ℝ) ^ (-(π.Cc * π.Dsc l g)) *
            ((∑ x ∈ π.atom l g, π.μ x) / hm π l g) :=
          mul_le_mul_of_nonneg_left s1 (mul_pos hX hY).le
      _ = (2 : ℝ) ^ (-(ε₁ * K)) * ((2 : ℝ) ^ (-(π.Cc * π.Dsc l g)) *
            (∑ x ∈ π.atom l g, π.μ x)) / hm π l g := by ring
      _ ≤ (2 : ℝ) ^ (-(ε₁ * K)) * (∑ g' ∈ sameV π l g j, π.μ g') / hm π l g := by
          apply div_le_div_of_nonneg_right _ hhm.le
          exact mul_le_mul_of_nonneg_left s2 hX.le
      _ ≤ (∑ g' ∈ (sameV π l g j).filter (fun g' =>
            gc θWj ((c : ℤ) - nE π l g dep - j) (Wv π l g j g') =
              gc θWj ((c : ℤ) - nE π l g dep - j) (Wv π l g j g)), π.μ g') / hm π l g :=
          div_le_div_of_nonneg_right hW hhm.le
      _ ≤ _ := hmassF
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(aSeg π T dep l g + 2 * ε₁ * K + π.Cc * π.Dsc l g)) :=
    Real.rpow_pos_of_pos two_pos _
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos
    (lt_of_lt_of_le hpos hchain)).2 hchain
  rw [Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1)] at hlog
  unfold fseq Covariance.fval
  linarith

end HorizInfo
end Halving
