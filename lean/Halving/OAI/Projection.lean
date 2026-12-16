-- Copied from github.com/openai/math, lean/OAI/Combinatorics/HalvingLines/Activity.lean (projection) and Greedy.lean (projection_eq_iff_slope, tied_projection), adapted to this project's toolchain.
module

public import Halving.OAI.Basic

@[expose] public section

namespace OAI

namespace PlanarHalving

namespace Sweep

noncomputable def projection (s : ℝ) (p : Point) : ℝ := p.2 - s * p.1

lemma projection_eq_iff_slope {p q : Point} (hx : p.1≠q.1) {s : ℝ} :
    projection s p=projection s q ↔ s=slope p q := by
  rw [slope,eq_div_iff (sub_ne_zero.mpr hx.symm)]
  unfold projection
  constructor <;> intro h <;> linarith

lemma tied_projection (p q : Point) (hx : p.1≠q.1) :
    projection (slope p q) p=projection (slope p q) q :=
  (projection_eq_iff_slope hx).mpr rfl
end Sweep

end PlanarHalving

end OAI
