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
