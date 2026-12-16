module

public import Halving.Forks.Cells
public import Halving.Forks.SegmentStarts

/-!
# §4.2: rare bifurcations of the real tree; flag and representative masses of a cell

RR is the information of the rare bifurcations of the real slope tree before stopping (summed over
the flags).  The flag and representative masses of a slope cell differ by at most 2/m, since only
the two end windows can be cut.
-/

@[expose] public section

namespace Halving.Forks

open Finset Real

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)

/-- The rare-bifurcation information of the real tree before stopping (total over flags). -/
noncomputable def RR (l τ : ℝ) : ℝ :=
  ∑ f, ∑ n ∈ Finset.range C.D,
    (if τ * Fintype.card Φ < (C.realTree.node n f).card ∧ C.realTree.rare l n f
      then C.realTree.inc n f else 0)

theorem cellSet_eq_Ico {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ℝ) (x : ι → ℝ) (n : ℕ) (k : ℤ) :
    cellSet θ x n k = Finset.univ.filter (fun i => θ + k * cw n ≤ x i ∧ x i < θ + (k + 1) * cw n) := by
  unfold cellSet
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact cidx_eq_iff

theorem cell_compare (n : ℕ) (k : ℤ) :
    |((cellSet C.θ C.S n k).card : ℝ) / Fintype.card Φ - ((cellSet C.θ C.r n k).card : ℝ) / C.m|
      ≤ 2 / C.m := by
  rw [cellSet_eq_Ico, cellSet_eq_Ico, C.card_flags]
  push_cast
  exact C.mass_compare _ _

theorem inc_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (T : NodeTree ι) (n : ℕ) (i : ι) :
    0 ≤ T.inc n i := by
  unfold NodeTree.inc
  apply Real.log_nonneg
  rw [le_div_iff₀ (by exact_mod_cast T.node_card_pos (n + 1) i), one_mul]
  exact_mod_cast Finset.card_le_card (T.node_succ_sub n i)

end FlagConfig

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)

theorem sum_by_cells {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ℝ) (x : ι → ℝ) (n : ℕ)
    (U : Finset ℤ) (hU : ∀ i, cidx θ n (x i) ∈ U) (G : ι → ℝ) :
    ∑ i, G i = ∑ k ∈ U, ∑ i ∈ cellSet θ x n k, G i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => cidx θ n (x i)) (t := U) (fun i _ => hU i)]
  rfl

end FlagConfig

end Halving.Forks
