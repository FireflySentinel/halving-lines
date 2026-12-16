module

public import Halving.Process.RandomChoices
public import Halving.Lemma5_3

/-!
# The random choices and Lemma 5.3: the hypothesis `hbd` of `Lemma5_3.hL53`

The near-midline split informations `E_∂` of the proof of Lemma 5.3 (`Lemma5_3.Bflag`,
`Lemma5_3.Ebdry`: within `2/A` of the parent height from the vertical midline, levels `j < nd`) at
the point of each flag are at most the boundary term `Choices.bnd` with `κ = 2/A` (Lemma 2.6), so for
the family `Choices.choiceFam` with `κs i = 2/A` the bound `bnd_total` gives
`E E_∂ ≤ K_{2.6} E Σ_sel D`, `K_{2.6} = m · Kgrid (2/A) C nd' J` (`hbd_L53`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Choices

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-- **`E_∂` at a flag is at most its boundary term** (Lemma 2.6 with `κ = 2/A`), for `nd ≤ Jt`. -/
theorem Bflag_le_bnd (π : Proc N Φ C) (hH : π.Hyp) {nd Jt : ℕ} (hnd : nd ≤ Jt) (l : ℕ) (g : Φ)
    (hδ : 0 < π.δK) (hC : 0 ≤ π.Cc) :
    Lemma5_3.Bflag π hH nd l g ≤ bnd π (2 / π.A) Jt l g := by
  have hD : 0 ≤ π.Dsc l g := by unfold Proc.Dsc Proc.scale; exact (Rectangles.Dh_pos hδ _).le
  have hg := Proc.good_of_flag hH l g
  have hm := tree_mass_eq π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) hg
  have hnn : ∀ j, 0 ≤ Boundary.countedTrunc (σN π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g))
      π.Cc (π.Dsc l g) (2 / π.A) (gshift π l (π.hist l g))
      (zN π (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)) j := fun j =>
    countedTrunc_nonneg (σN_mono π _ _ _ _ _) (σN_nonneg π _ _ _ _ _) hC hD _ _ j
  unfold Lemma5_3.Bflag bnd Bterm
  refine le_trans (sum_le_sum fun j _ => ?_)
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hnd) fun j _ _ => hnn j)
  set T := Proc.treeOf hH l g
  set x := Proc.ptOf hH l g
  have hmj : ∀ i, T.mass i x = σN π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g)
      (Boundary.cell (gshift π l (π.hist l g)) i (zN π (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g))) :=
    fun i => hm i x
  by_cases hc : (2 : ℝ) ^ (-π.Dsc l g) ≤ T.mass j x ∧ Lemma5_3.nearMid π l g j
  · rw [if_pos hc]
    have hnear : Boundary.NearBdry (2 / π.A) (gshift π l (π.hist l g)) j
        (zN π (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)) := by
      apply nearBdry_of_ycell π l _ _ _ j (π.P g) (π.rootW_pos hg) (π.rootH_pos hg)
      have h2 := hc.2
      unfold Lemma5_3.nearMid at h2
      rw [show 2 / π.A * (π.rootH (π.hist l g) (π.cOf l g) / 2 ^ j) =
        2 * (π.rootH (π.hist l g) (π.cOf l g) / 2 ^ j) / π.A by ring]
      exact h2
    have hgs : gshift π l (π.hist l g) =
        nshift (π.J + 1) (svec ((π.θ l (π.hist l g)).1, (π.θ l (π.hist l g)).2.1)) := rfl
    unfold Boundary.countedTrunc
    rw [← hgs, ← hmj j, if_pos ⟨hc.1, hnear⟩]
    unfold Boundary.truncInfo
    rw [← hmj j, ← hmj (j + 1)]
    by_cases h0 : T.mass (j + 1) x = 0
    · rw [if_pos h0, h0, zero_div, Real.logb_zero, neg_zero]
      exact min_le_right _ _
    · rw [if_neg h0, ← Real.logb_inv, inv_div]
  · rw [if_neg hc]
    exact hnn j

variable (I : Input N Φ C) (Pa : Params) {m : ℕ} (κs : Fin m → ℝ) (Jt L : ℕ) [NeZero L]

/-- **`hbd` of `Lemma5_3.hL53` for the family `choiceFam`** (Lemma 2.6 for the chosen shifts): if one of
the terms is `κs i = 2/A` (`A ≥ 4`), `nd ≤ Jt ≤ J` and `n ≤ L`, then
`E E_∂ ≤ K_{2.6} E Σ_sel D` with `K_{2.6} = m · Kgrid (2/A) C Jt J`. -/
theorem hbd_L53 (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (hC : 0 ≤ Pa.Cc) (hJt : Jt ≤ Pa.J)
    (hA : 4 ≤ Pa.A) (i : Fin m) (hκ : κs i = 2 / Pa.A) {nd n : ℕ} (hnd : nd ≤ Jt) (hn : n ≤ L)
    (hH : ∀ ω, (choiceFam I Pa κs Jt L ω).Hyp) :
    Packing.avg (wθ L Pa.δK) (fun ω => Lemma5_3.Ebdry (choiceFam I Pa κs Jt L ω) (hH ω) nd n) ≤
      (m * Kgrid (κs i) Pa.Cc Jt Pa.J) *
        Packing.avg (wθ L Pa.δK) (fun ω => Packing.Dsel (choiceFam I Pa κs Jt L ω) n) := by
  have hA0 : 0 < Pa.A := by linarith
  have hκ0 : 0 < κs i := by rw [hκ]; positivity
  have hκ1 : κs i ≤ 1 / 2 := by
    rw [hκ, div_le_iff₀ hA0]; linarith
  refine le_trans ?_ (bnd_total I Pa κs Jt L hδ hR hC hJt i hκ0 hκ1 hn)
  refine Packing.avg_mono (fun ω => wθ_nonneg hδ hR ω) fun ω => ?_
  unfold Lemma5_3.Ebdry
  refine Packing.Ex_mono _ fun g => sum_le_sum fun l _ => ?_
  by_cases hs : (choiceFam I Pa κs Jt L ω).selected l g
  · rw [if_pos hs, if_pos hs, hκ]
    exact Bflag_le_bnd (choiceFam I Pa κs Jt L ω) (hH ω) hnd l g hδ hC
  · rw [if_neg hs, if_neg hs]

end Choices
end Halving
