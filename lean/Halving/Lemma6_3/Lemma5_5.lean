module

public import Halving.Lemma6_3.Lemma5_5Flags
public import Halving.Lemma6_3.Defs

/-!
# Lemma 6.3: Lemma 5.5 on the history cells of the process

`hypL55_of_flags`: for the process `π : Process.Proc` built on a `Flags.FlagSetup` `F` (coordinates,
slopes and local mass of `F`, every flag of `π` a flag of `F`), the hypothesis
`Lemma6_3.HypL55 π q c₂ c₃ c₅ α` of Lemma 6.3 (Lemma 5.5, `lem:dispersed`, on every history cell, in
the native form of `eq6_8_seg`) holds, with `c₂` depending only on `p`, `c₃` only on `p, α`,
`c₅` only on `p, α, q`.  (2.1) and Lemma 5.4 enter as `Lemma5_5.Hyp_eq2_1 p`,
`Lemma5_5.Hyp_lemma5_4 p`; `hypL55_dExp` fills them with `sum_act_rpow_le`, `lemma5_4_shallow`
for `p = 1/dExp`, `dExp < 1`.

On the history cell of `g` after `l` segments, the law of Lemma 5.5 is the conditional law of the
flag (`condH`), the slope cells are the next end angle cells `Icell (cOf l ·)` (ordered by their
left ends), `I = Icell` of the current cell, `U = Usp` of the history; Lemma 5.5 is
`Lemma5_5Flags.lemma5_5_flags`.  Its entropy term is `∑ μ t_l` and its cost term is
`∑ μ log₂(rr(3l)/rr(3l+1))` (multiplied by the probability of the cell).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Lemma6_3

open Finset Process LowerBound Rectangles

/-- Sums over the subtype of a finite set, filtered. -/
theorem sum_sub_filter {Φ : Type} (H : Finset Φ) (P : Φ → Prop) [DecidablePred P] (f : Φ → ℝ) :
    ∑ x : {ω // ω ∈ H} with P x.1, f x.1 = ∑ ω ∈ H with P ω, f ω := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_coe_sort H (fun ω => if P ω then f ω else 0)

/-- Grouping a filtered sum of fibre sums. -/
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
