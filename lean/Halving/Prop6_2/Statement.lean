import Halving.Prop6_2.TreeModel
import Halving.Prop6_2.TreeHyp
import Halving.Prop6_2.Prop4_5

/-!
# Proposition 6.2: the final form

`prop6_2_final`: Proposition 6.2 (prop:upper) on the tree model (`TreeInput.treeInput M σ`) with the
random choices (`Choices.choiceFam`).  Proposition 3.1 enters through `P31Concl`
(`exists_P31Concl` from `Prop3_1.prop3_1`), the hypotheses of §3 on the segment atoms are `Hy_A`, and
Proposition 4.5 on the selected segments is `h45_A45` (from the selection `Sel` of the tree model,
`prop4_5_cover`).  Only numerical conditions on the parameters remain, together with the data of
(6.2)–(6.3) (`Packing.HypEq6_2`, `RData`) used for `E v ≤ C_v W_*`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Prop6_2

open Finset Process HorizInfo Choices TreeInput SlopeTree

section Final

variable (M : TreeModel) (σp : SegPar) (Pa : Params) {m : ℕ} (κs : Fin m → ℝ) (Jt L : ℕ)
  [NeZero L]

/-- **Proposition 6.2** (prop:upper): `ℋ ≤ ζ W_*` for the tree model and the random choices,
under numerical conditions on the parameters only (and the data of (6.2), (6.3)). -/
theorem prop6_2_final (hA : 1 ≤ Pa.A) (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (hC1 : 1 ≤ Pa.Cc)
    {n J : ℕ} (hn : n ≤ L) (hJJ : J ≤ Jt) (hJt : Jt ≤ Pa.J)
    (hJ : ∀ ω l g, Proc.leafDepth (hyp_A (choiceFam (treeInput M σp) Pa κs Jt L ω) rfl hA) l g ≤ J)
    (i : Fin m) (hκ0 : 0 < κs i) (hκ1 : κs i ≤ 1 / 2)
    {gg Cl Λ ε CB : ℝ} (hoK : σp.o < σp.K) (hKpos : 0 < σp.K) (hα0 : 0 < σp.α) (hα1 : σp.α < 1)
    (hgg0 : 0 < gg) (hgg : gg ≤ σp.g1) (hlam : 0 < σp.lam) (hlam' : σp.lam < 1)
    (hCl : (1 / (-Real.logb 2 (1 - σp.lam)) + 1) * (-Real.logb 2 σp.lam) ≤ Cl) (hB : 1 ≤ σp.B)
    (he : 2 * σp.e ≤ Prop3_1.nu σp.α gg / 4) (he' : Cl * σp.e' ≤ Prop3_1.nu σp.α gg / 4)
    (hBK : Cl * ((σp.Q : ℝ) + 2) * ((Cl + σp.e) * σp.K / σp.B + 2) ≤
      Prop3_1.nu σp.α gg * σp.K / 2)
    (hδν : Pa.δK ≤ Prop3_1.nu σp.α gg * σp.K) (hΛ₀Λ : lam0Cov Cl σp.e σp.Q ≤ Λ)
    (hΛ : lam0Cov Cl σp.e σp.Q * σp.K + Prop3_1.nu σp.α gg * σp.K + (Pa.Cc + 1) * Pa.δK ≤
      Λ * σp.K)
    (hP : P31Concl σp.α σp.γ gg (κs i) Pa.A Λ ε σp.r0 σp.B CB σp.K) (hε : 0 ≤ ε) (hCB : 0 ≤ CB)
    {q Cq Cv C8 d Lc E52 a0 epsC43 ellMax s x : ℝ}
    (H : Packing.HypEq6_2 (choiceFam (treeInput M σp) Pa κs Jt L) Pa q Cq Cv C8 n d Lc E52 a0 epsC43
      ellMax s x)
    (Rd : ∀ ω, (choiceFam (treeInput M σp) Pa κs Jt L ω).model.RData q Cq Cv C8)
    (hRd : ∀ ω, (Rd ω).rr = (choiceFam (treeInput M σp) Pa κs Jt L ω).rr)
    {C7 W Ncal Cs ζ : ℝ} (hC7 : 0 ≤ C7)
    (hDsel : Packing.avg (wθ L Pa.δK) (fun ω => Packing.Dsel (choiceFam (treeInput M σp) Pa κs Jt L ω) n) ≤
      C7 * W)
    (hrest : (d - 1 / q) * (a0 * Lc + epsC43) + Packing.err_eq6_1 Pa.b0 n +
      Packing.errB q Cq Cv C8 n + Packing.err_eq6_2 d E52 ellMax s x epsC43 ≤ W)
    (hW : W = Rectangles.Dbar Pa.δK Pa.nR * Ncal) (hN : 0 < Ncal) (hnC : (n : ℝ) ≤ Cs * Ncal)
    (h1 : m * Kgrid (κs i) Pa.Cc Jt Pa.J * Cs ≤ ζ / 6)
    (h2 : 3 * Pa.Cc * Cs * (2 : ℝ) ^ (-(Prop3_1.nu σp.α gg * σp.K / 3)) ≤ ζ / 6)
    (h3 : 3 * Pa.Cc * ((1 + 2 / (1 - d)) * (1 + 2 * C7) * (Pa.Cc + 1)) *
      Rectangles.Dbar Pa.δK Pa.nR / (Prop3_1.nu σp.α gg * σp.K) ≤ ζ / 6)
    (h4 : Pa.Cc * Cs * ε ≤ ζ / 6) (h5 : 2 * Pa.Cc * CB * Cs / Pa.nR ≤ ζ / 6)
    (h6 : Cs * (1 + CB) / (Rectangles.Dbar Pa.δK Pa.nR * Real.log 2) ≤ ζ / 6) :
    Packing.avg (wθ L Pa.δK) (fun ω =>
      Packing.Hsum (hyp_A (choiceFam (treeInput M σp) Pa κs Jt L ω) rfl hA) n) ≤ ζ * W :=
  prop6_2_A M σp Pa κs Jt L hA hδ hR hC1 hn hJJ hJt hJ i hκ0 hκ1 hKpos hα0 hα1 hgg0 hδν hΛ₀Λ hΛ
    hP hε hCB (fun ω l g => Hy_A (π := choiceFam (treeInput M σp) Pa κs Jt L ω) rfl hA hoK l g)
    (fun ω l g hs => h45_A45 (choiceFam (treeInput M σp) Pa κs Jt L ω) rfl hgg hlam hlam' hCl hB he he'
      hBK l g hs)
    H Rd hRd hC7 hDsel hrest hW hN hnC h1 h2 h3 h4 h5 h6

end Final

end Prop6_2
end Halving
