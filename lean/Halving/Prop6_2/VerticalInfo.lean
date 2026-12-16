module

public import Halving.Prop6_2

/-!
# The vertical information `E v` of (6.3) and its bound

* `vInfo_eq_vl`: the vertical information `HorizInfo.vInfo` of segment `l+1` is the `v_l` of the
  segment model (`Rectangles.SegModel.vl`, the information of step `3l+1` of the history filtration).
* `Ev_eq_avg`: `HorizInfo.Ev` is the average over the random choices of `Packing.Ev`.
* `Ev_le`: from (6.3) (`Packing.eq6_3`) and `E z ≥ 0`,
  `E v ≤ (1 + 2/(1-d)) (1 + 2C₇) (C + 1) W` once the terms of the bracket of (6.3) other than
  `C W` add up to at most `W`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Prop6_2

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-- **`v_l` of §6.1 is the `v_l` of the segment model**: the vertical information of segment
`l+1` is the conditional information of step `3l+1` (the strip given the history and the end
cell). -/
theorem vInfo_eq_vl (π : Proc N Φ C) (l : ℕ) (g : Φ) : HorizInfo.vInfo π l g = π.model.vl l g := by
  unfold HorizInfo.vInfo Rectangles.SegModel.vl Rectangles.Filt.info Rectangles.Filt.cond Rectangles.Filt.am
    Rectangles.atomMass Rectangles.massOf
  congr 1
  congr 1
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext g'
    simp only [mem_filter, mem_univ, true_and]
    exact (π.obs32_eq l g' g).symm
  · refine sum_congr ?_ fun _ _ => rfl
    ext g'
    simp only [mem_filter, mem_univ, true_and]
    exact (π.obs31_eq l g' g).symm

/-- **`E v` of (6.3) is the average over the random choices of `Packing.Ev`.** -/
theorem Ev_eq_avg {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (n : ℕ) :
    HorizInfo.Ev pθ π n = Packing.avg pθ (fun θ => Packing.Ev (π θ) n) := by
  unfold HorizInfo.Ev Packing.avg Packing.Ev Packing.Ex Rectangles.SegModel.v
  exact sum_congr rfl fun θ _ => congrArg (pθ θ * ·) (sum_congr rfl fun g _ =>
    congrArg ((π θ).μ g * ·) (sum_congr rfl fun l _ => vInfo_eq_vl (π θ) l g))

/-- **The bound on `E v`** from (6.3): with `C_v = (1 + 2/(1-d)) (1 + 2C₇) (C + 1)`,
`E v ≤ C_v W` once the terms of the bracket of (6.3) other than `C W` add up to at most `W`
(the hypotheses of `Packing.eq6_3` are taken as they are). -/
theorem Ev_le {Θ : Type} [Fintype Θ] {pθ : Θ → ℝ} {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ}
    {q Cq Cv C8 d L E52 a0 epsC43 ellMax s x : ℝ}
    (hw : ∀ θ, 0 ≤ pθ θ) (hw1 : ∑ θ, pθ θ = 1)
    (H : Packing.HypEq6_2 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr)
    (C7 W : ℝ) (hC7 : 0 ≤ C7) (hW : 0 ≤ W)
    (hDsel : Packing.avg pθ (fun θ => Packing.Dsel (π θ) n) ≤ C7 * W)
    (hrest : (d - 1 / q) * (a0 * L + epsC43) + Packing.err_eq6_1 Pa.b0 n +
      Packing.errB q Cq Cv C8 n + Packing.err_eq6_2 d E52 ellMax s x epsC43 ≤ W) :
    HorizInfo.Ev pθ π n ≤ (1 + 2 / (1 - d)) * (1 + 2 * C7) * (Pa.Cc + 1) * W := by
  rw [Ev_eq_avg]
  have h3 := Packing.eq6_3 hw hw1 H R hR C7 W hC7 hW hDsel
  have hz : 0 ≤ Packing.avg pθ (fun θ => Packing.Ez (π θ) n) :=
    Packing.avg_nonneg hw fun θ => Packing.Ez_nonneg (π := π θ) n
  have hβ : 0 < 1 - d := by linarith [H.hd1]
  have hK : 0 ≤ (1 + 2 / (1 - d)) * (1 + 2 * C7) := by positivity
  have hb : Pa.Cc * W + (d - 1 / q) * (a0 * L + epsC43) + Packing.err_eq6_1 Pa.b0 n +
      Packing.errB q Cq Cv C8 n + Packing.err_eq6_2 d E52 ellMax s x epsC43 ≤ (Pa.Cc + 1) * W := by
    linarith
  have h4 := mul_le_mul_of_nonneg_left hb hK
  calc Packing.avg pθ (fun θ => Packing.Ev (π θ) n)
      ≤ (1 + 2 / (1 - d)) * (1 + 2 * C7) * (Pa.Cc * W + (d - 1 / q) * (a0 * L + epsC43) +
          Packing.err_eq6_1 Pa.b0 n + Packing.errB q Cq Cv C8 n +
          Packing.err_eq6_2 d E52 ellMax s x epsC43) := by linarith
    _ ≤ (1 + 2 / (1 - d)) * (1 + 2 * C7) * ((Pa.Cc + 1) * W) := h4
    _ = (1 + 2 / (1 - d)) * (1 + 2 * C7) * (Pa.Cc + 1) * W := by ring

end Prop6_2
end Halving
