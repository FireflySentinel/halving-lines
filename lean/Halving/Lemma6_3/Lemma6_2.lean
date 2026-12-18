module

public import Halving.Lemma6_3.Lemma6_2Flags
public import Halving.Lemma6_3.Defs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Lemma6_3

open Finset Process LowerBound Rectangles

theorem sum_sub_filter {Φ : Type} (H : Finset Φ) (P : Φ → Prop) [DecidablePred P] (f : Φ → ℝ) :
    ∑ x : {ω // ω ∈ H} with P x.1, f x.1 = ∑ ω ∈ H with P ω, f ω := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_coe_sort H (fun ω => if P ω then f ω else 0)

theorem sum_fiber_filter {Ψ : Type} [Fintype Ψ] {n : ℕ} (cell : Ψ → Fin n) (ν : Ψ → ℝ)
    (P : Fin n → Prop) [DecidablePred P] :
    ∑ J ∈ univ.filter P, ∑ x with cell x = J, ν x = ∑ x with P (cell x), ν x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun x => P (cell x)))
    (t := univ.filter P) (g := cell) (fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩)]
  refine Finset.sum_congr rfl fun J hJ => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
  constructor
  · rintro rfl; exact ⟨hJ, rfl⟩
  · rintro ⟨-, h⟩; exact h

end Lemma6_3
end Halving

end
