module

public import Halving.Prop6_2.Prop3_1Start

/-!
# Proposition 6.2: Proposition 3.1 at the start of the segments, the translation

For the atom of the history `h = hist l g` (law `σ`, normalised coordinates of §6.3):
* `Hy_of`: the hypotheses of §3 (`Prop3_1.Hyp`), from the stopping and major-cell facts of the tree model;
* `mass_Xn`: the children of `X_j` in the form of `Prop3_1.Admissible`;
* `link_end`, `dcell_end`: with the dyadic angle cells (`HorizInfo.Link`) the final cell of the segment is
  the cell of relative depth `n` of the normalised slope;
* `Rset_sub`: `ℛ_j(f)` of the process (`Rset`) lies in `ℛ_j(f)` of (3.3) (`Prop3_1.Rset`);
* `prop31At_of`: Proposition 3.1 (`P31Concl`) gives `Prop31At` with `Eset62`, `Xset62`, given
  Proposition 4.5 on the selected segments in the form of `Prop3_1.Gset` and `Prop3_1.Cover`.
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

section Coord

variable {π : Proc N Φ C} (hH : π.Hyp)

theorem xN_hist {l : ℕ} {g g' : Φ} (e : π.hist l g' = π.hist l g) : xN π l g' = xN π l g := by
  funext x; unfold xN; rw [e]

theorem yN_hist {l : ℕ} {g g' : Φ} (e : π.hist l g' = π.hist l g) : yN π l g' = yN π l g := by
  funext x; unfold yN c0; rw [e]

theorem sN_hist {l : ℕ} {g g' : Φ} (e : π.hist l g' = π.hist l g) : sN π l g' = sN π l g := by
  funext x; unfold sN c0; rw [e]

include hH in
/-- On the atom of a history the normalised abscissa lies in `[0,1)`. -/
theorem xN_mem_hist {l : ℕ} {g g' : Φ} (e : π.hist l g' = π.hist l g) :
    0 ≤ xN π l g g' ∧ xN π l g g' < 1 := by
  obtain ⟨h1, h2, h3⟩ := Proc.hist_props hH l g'
  rw [e] at h1 h2 h3
  obtain ⟨hx1, hx2⟩ := h3 _ h2
  have hW : 0 < rootW (π.hist l g) := by unfold rootW; linarith
  have f1 := frac_nonneg π.J (π.θ l (π.hist l g)).1
  have f2 := frac_lt_one π.J (π.θ l (π.hist l g)).1
  unfold xN Proc.rootX
  unfold rootW at hW ⊢
  constructor
  · apply div_nonneg _ hW.le; nlinarith
  · rw [div_lt_one hW]; nlinarith

include hH in
theorem sN_mem (l : ℕ) (g : Φ) : 0 ≤ sN π l g g ∧ sN π l g g < 1 := by
  have hm := hH.mem_cell l g
  unfold Proc.Icell at hm
  have hw := hH.wc_pos (π.cell l (π.S g))
  unfold sN c0
  rw [Proc.hist_fst]
  constructor
  · exact div_nonneg (by linarith [hm.1]) hw.le
  · rw [div_lt_one hw]; linarith [hm.2]

end Coord

/-! ## The hypotheses of §3 on the atom -/

theorem Hy_of {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (T : Segments.FlagTree Φ) (dep : C → ℕ)
    (lam0 : ℝ) (K : ℕ) (g₀ : Φ)
    (hstop : ∀ f f' : (sdOf π l T dep lam0).Om (π.hist l g₀), ∀ i,
      Covariance.dcell i (sN π l f.1 f.1) = Covariance.dcell i (sN π l f'.1 f'.1) →
        (i < nE π l f.1 dep ↔ i < nE π l f'.1 dep))
    (hmaj : ∀ (f : (sdOf π l T dep lam0).Om (π.hist l g₀)) i,
      (sdOf π l T dep lam0).major (π.hist l g₀) i (Covariance.dcell i (sN π l f.1 f.1)) →
        i < nE π l f.1 dep)
    (hK : ∀ f : (sdOf π l T dep lam0).Om (π.hist l g₀),
      ((range (nE π l f.1 dep)).filter (fun i => (sdOf π l T dep lam0).major (π.hist l g₀) i
        (Covariance.dcell i (sN π l f.1 f.1)))).card ≤ K) :
    (sdOf π l T dep lam0).Hy (π.hist l g₀) K := by
  set d := sdOf π l T dep lam0
  have hμ : ∀ g, 0 < d.μ g := π.μ_pos
  exact
    { nonneg := fun f => div_nonneg (π.μ_pos f.1).le (d.hm_pos hμ g₀).le
      total := d.sum_σ hμ g₀
      x_mem := fun f => by
        show 0 ≤ xN π l f.1 f.1 ∧ xN π l f.1 f.1 < 1
        exact xN_mem_hist hH rfl
      S_mem := fun f => sN_mem hH l f.1
      xy_P := fun f f' hP => by
        have e1 : π.hist l f.1 = π.hist l g₀ := f.2
        have e2 : π.hist l f'.1 = π.hist l g₀ := f'.2
        have hP' : π.P f.1 = π.P f'.1 := hP
        constructor
        · show xN π l f.1 f.1 = xN π l f'.1 f'.1
          rw [xN_hist e1, xN_hist e2]; unfold xN; rw [hP']
        · show yN π l f.1 f.1 = yN π l f'.1 f'.1
          rw [yN_hist e1, yN_hist e2]; unfold yN; rw [hP']
      stop := fun f f' i h => hstop f f' i h
      major_lt := fun f i h => hmaj f i h
      major_K := fun f => hK f }

/-! ## The children of `X_j` -/

theorem hm_sdOf (π : Proc N Φ C) (l : ℕ) (T : Segments.FlagTree Φ) (dep : C → ℕ) (lam0 : ℝ)
    (g : Φ) : (sdOf π l T dep lam0).hm (π.hist l g) = hm π l g := by
  unfold SD.hm hm sdOf
  congr

theorem mass_Xn {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (T : Segments.FlagTree Φ) (dep : C → ℕ)
    (lam0 : ℝ) (g : Φ) (j : ℕ) (b : ℤ) (hb : 0 ≤ b) :
    MutualInfo.mass (sig π l g) (Xn π l g (j + 1)) b.toNat =
      Covariance.mass ((sdOf π l T dep lam0).σ (π.hist l g))
        {f' | Covariance.dcell (j + 1) (xN π l f'.1 f'.1) = b} := by
  set d := sdOf π l T dep lam0
  unfold MutualInfo.mass Covariance.mass
  have e1 : ∀ g', (if Xn π l g (j + 1) g' = b.toNat then sig π l g g' else 0) =
      if π.hist l g' = π.hist l g then
        (if Covariance.dcell (j + 1) (xN π l g' g') = b then π.μ g' / hm π l g else 0) else 0 := by
    intro g'
    by_cases e : π.hist l g' = π.hist l g
    · rw [if_pos e]
      have hx := xN_mem_hist hH e
      have hx' : xN π l g' g' = xN π l g g' := by rw [xN_hist e]
      have hX : (Xn π l g (j + 1) g' : ℤ) = Covariance.dcell (j + 1) (xN π l g g') := by
        unfold Xn ccell
        rw [if_pos hx]
        exact Int.toNat_of_nonneg (Int.floor_nonneg.2 (mul_nonneg (by positivity) hx.1))
      have hiff : Xn π l g (j + 1) g' = b.toNat ↔ Covariance.dcell (j + 1) (xN π l g' g') = b := by
        rw [hx', ← hX]
        constructor
        · intro h; rw [h]; exact Int.toNat_of_nonneg hb
        · intro h; omega
      by_cases hc : Covariance.dcell (j + 1) (xN π l g' g') = b
      · rw [if_pos (hiff.2 hc), if_pos hc]; unfold sig; rw [if_pos e]
      · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]
    · rw [if_neg e]
      split_ifs <;> first | rfl | (unfold sig; rw [if_neg e])
  rw [sum_congr rfl fun g' _ => e1 g', ← sum_filter]
  have e2 : ∀ f : d.Om (π.hist l g), {f' : d.Om (π.hist l g) |
      Covariance.dcell (j + 1) (xN π l f'.1 f'.1) = b}.indicator (d.σ (π.hist l g)) f =
      (fun g' => if Covariance.dcell (j + 1) (xN π l g' g') = b then π.μ g' / hm π l g else 0) f.1 := by
    intro f
    by_cases hc : Covariance.dcell (j + 1) (xN π l f.1 f.1) = b
    · rw [Set.indicator_of_mem (show f ∈ {f' : d.Om (π.hist l g) |
        Covariance.dcell (j + 1) (xN π l f'.1 f'.1) = b} from hc)]
      show π.μ f.1 / d.hm (π.hist l g) = if Covariance.dcell (j + 1) (xN π l f.1 f.1) = b then
        π.μ f.1 / hm π l g else 0
      rw [if_pos hc, hm_sdOf]
    · rw [Set.indicator_of_notMem (show f ∉ {f' : d.Om (π.hist l g) |
        Covariance.dcell (j + 1) (xN π l f'.1 f'.1) = b} from hc)]
      show (0 : ℝ) = if Covariance.dcell (j + 1) (xN π l f.1 f.1) = b then π.μ f.1 / hm π l g else 0
      rw [if_neg hc]
  rw [sum_congr rfl fun f _ => e2 f]
  exact Finset.sum_subtype (univ.filter (fun g' => π.hist l g' = π.hist l g))
    (fun x => by simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl)
    (fun g' => if Covariance.dcell (j + 1) (xN π l g' g') = b then π.μ g' / hm π l g else 0)

end Prop6_2
end Halving
