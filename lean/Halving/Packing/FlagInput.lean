module

public import Halving.Packing
public import Halving.SlopeTree

/-!
# The process on the tree models

The input of the process (`Process.Input`) for a tree model `M : SlopeTree.TreeModel`: the
points and coordinates of the setup `M.F`, equally likely flags `M.Φ`, the point `M.pt` and the
slope `flagSlope` of a flag, the local mass `M.F.r` of the flag setup; the end angle cells, their
parents and intervals, and the selection of the segments are arguments (from the
segments of the tree model).

* `inputOf`: this input.
* `exists_rdata_tree`: (5.1), (5.4), (5.3) and §5 for `M.F.r` give, with constants independent of
  the model, the local masses (`Rectangles.SegModel.RData`) of every process on such an input
  (hypotheses `rdata` of `Packing.HypEq6_2`, `eq6_3`, `thm2_2_lower`).
* `pt_mass_le`: every point has total flag mass at most `1/c = 1/(bN)` (hypothesis `hpt` of
  `thm2_2_lower` with Lemma 2.4 and `N ≥ m^{10}`).
* `ell_le_tree`: `ℓ ≤ log₂ (m c)` (the bound `ℓ_max` of (6.2)).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Classical

namespace Halving
namespace Packing

open Finset Process SlopeTree Flags

variable {C : Type} [DecidableEq C]

/-- **The input of the process on a tree model.** -/
def inputOf (M : TreeModel) (hxy : Function.Injective fun p => (M.F.x p, M.F.y p))
    (cell : ℕ → ℝ → C) (parent : ℕ → C → C)
    (cell_parent : ∀ l s, cell l s = parent l (cell (l + 1) s))
    (cell_zero : ∀ s s', cell 0 s = cell 0 s') (sc wc : C → ℝ)
    (sel : ℕ → Fin M.N → C → Bool) : Input M.N M.Φ C where
  x := M.F.x
  y := M.F.y
  xy_inj := hxy
  μ := fun _ => 1 / (Fintype.card M.Φ : ℝ)
  μ_pos := fun _ => one_div_pos.2 M.card_pos
  μ_sum := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel M.card_pos.ne']
  P := M.pt
  S := fun f => M.F.flagSlope f.1
  cell := cell
  parent := parent
  cell_parent := cell_parent
  cell_zero := cell_zero
  sc := sc
  wc := wc
  sel := sel
  r := M.F.r

/-- **The local masses on the tree models**: with `q > p ≥ 1` and `Flags.Prop_eq2_1 p` ((2.1)) there
are constants `C_q, C_v, C₈ > 0`, independent of the model, such that every process whose
coordinates, flags and local mass are those of a model `M` has an `RData` with `rr = Proc.rr`. -/
theorem exists_rdata_tree {p q : ℝ} (hp : 1 ≤ p) (h4 : Prop_eq2_1 p) (hq : p < q) :
    ∃ Cq Cv C8 : ℝ, 0 < Cq ∧ 0 < Cv ∧ 0 < C8 ∧
      ∀ (M : TreeModel) (π : Proc M.N M.Φ C), π.Hyp → π.x = M.F.x → π.y = M.F.y →
        π.r = M.F.r → π.P = M.pt → π.S = (fun f => M.F.flagSlope f.1) →
        ∃ R : π.model.RData q Cq Cv C8, R.rr = π.rr := by
  obtain ⟨Cq, hCq, h51⟩ := flag_R_eq5_1 hp h4 hq
  obtain ⟨Cv, hCv, h54⟩ := flag_R_eq5_4
  obtain ⟨C8, hC8, h53⟩ := flag_R_eq5_3
  refine ⟨Cq, Cv, C8, hCq, hCv, hC8, fun M π hH hx hy hr hP hS => ?_⟩
  have e5_1 : R_eq5_1 π.r q Cq := by rw [hr]; exact h51 M.F
  have e5_4 : R_eq5_4 π.x π.y π.r Cv := by rw [hx, hy, hr]; exact h54 M.F
  have e5_3 : R_eq5_3 π.x π.y π.r C8 := by rw [hx, hy, hr]; exact h53 M.F
  have hflag : ∀ g, ∃ f ∈ M.F.flags, π.P g = f.2 ∧ π.S g = M.F.flagSlope f := fun g =>
    ⟨g.1, g.2, by rw [hP]; rfl, by rw [hS]⟩
  exact ⟨π.rdata hH e5_1 e5_4 e5_3 (π.Rpos_of_flags M.F hr hflag) (π.Rinit_of_flags M.F hr), rfl⟩

/-- The input `inputOf` gives the hypotheses of `exists_rdata_tree`. -/
theorem inputOf_fields (M : TreeModel) (hxy : Function.Injective fun p => (M.F.x p, M.F.y p))
    (cell : ℕ → ℝ → C) (parent : ℕ → C → C)
    (cell_parent : ∀ l s, cell l s = parent l (cell (l + 1) s))
    (cell_zero : ∀ s s', cell 0 s = cell 0 s') (sc wc : C → ℝ) (sel : ℕ → Fin M.N → C → Bool)
    (π : Proc M.N M.Φ C)
    (hI : π.toInput = inputOf M hxy cell parent cell_parent cell_zero sc wc sel) :
    π.x = M.F.x ∧ π.y = M.F.y ∧ π.r = M.F.r ∧ π.P = M.pt ∧
      π.S = (fun f => M.F.flagSlope f.1) ∧ π.μ = (fun _ => 1 / (Fintype.card M.Φ : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · show _ = _
    first
    | exact congrArg Input.x hI
    | exact congrArg Input.y hI
    | exact congrArg Input.r hI
    | exact congrArg Input.P hI
    | exact congrArg Input.S hI
    | exact congrArg Input.μ hI

/-- **Point masses** (§6.2): every point carries total flag mass at most `1/c = 1/(bN)` (each
window gives it at most one flag). -/
theorem pt_mass_le (M : TreeModel) (π : Proc M.N M.Φ C)
    (hμ : π.μ = fun _ => 1 / (Fintype.card M.Φ : ℝ)) (hP : π.P = M.pt) (p : Fin M.N) :
    ∑ g ∈ univ.filter (fun g => π.P g = p), π.μ g ≤ 1 / M.F.c := by
  rw [hμ, hP, sum_const, nsmul_eq_mul]
  have hc : ((univ.filter fun g => M.pt g = p).card : ℝ) ≤ M.F.m := by
    by_cases hne : (univ.filter fun g => M.pt g = p).Nonempty
    · obtain ⟨f, hf⟩ := hne
      have hfp : M.pt f = p := (mem_filter.1 hf).2
      have h1 := fiber_card_le M.F f
      have e : (univ.filter fun g => M.pt g = p) =
          (univ.filter fun g : Fl M.F => ptF M.F g = ptF M.F f) := by
        ext g
        simp only [mem_filter, mem_univ, true_and]
        rw [← hfp]
        rfl
      rw [e]
      exact_mod_cast h1
    · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, Nat.cast_zero]
      exact Nat.cast_nonneg _
  rw [M.card_Φ, Nat.cast_mul]
  have hm : (0 : ℝ) < M.F.m := M.m_pos
  have hcpos : (0 : ℝ) < M.F.c := by exact_mod_cast M.F.c_pos
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hcpos]
  nlinarith

/-- `ℓ ≤ log₂ (m c)` for equally likely flags (`ℓ_max` of (6.2)). -/
theorem ell_le_tree (M : TreeModel) (π : Proc M.N M.Φ C)
    (hμ : π.μ = fun _ => 1 / (Fintype.card M.Φ : ℝ)) (n : ℕ) (g : M.Φ) :
    π.model.ell n g ≤ Real.logb 2 ((M.F.m : ℝ) * M.F.c) := by
  have h := ell_le (π := π) n g
  have e : π.μ g = 1 / (Fintype.card M.Φ : ℝ) := by rw [hμ]
  rw [e, one_div, Real.logb_inv, neg_neg, M.card_Φ, Nat.cast_mul] at h
  exact h

end Packing
end Halving
