module

public import Halving.Process.Subdivision
public import Halving.Process.Tail
public import Halving.Process.RandomChoices
public import Halving.Process.TreeInput

@[expose] public section

noncomputable section

open Classical Filter

namespace Halving
namespace Prop3_8

open Finset Process SlopeTree TreeInput Packing

def ks (Pa : Params) (κx : ℝ) : Fin 3 → ℝ := ![2 / Pa.A, Pa.κ, κx]

abbrev fam (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n] :
    (Choices.Draw n Pa.nR Pa.J) → Proc M.N M.Φ (ℕ × ℤ) :=
  Choices.choiceFam (treeInput M σ) Pa n

theorem canonicalLength_spec (M : TreeModel) (σ : SegPar) (hK : 1 ≤ σ.K) (g : M.Φ) :
    (pth M σ g).nM < bM σ.o σ.K (canonicalLength M σ) := by
  unfold canonicalLength
  rw [bM_succ]
  have hle : (pth M σ g).nM ≤ univ.sup (fun g' : M.Φ => (pth M σ g').nM) :=
    le_sup (f := fun g' : M.Φ => (pth M σ g').nM) (mem_univ g)
  have hmul : univ.sup (fun g' : M.Φ => (pth M σ g').nM) ≤
      univ.sup (fun g' : M.Φ => (pth M σ g').nM) * σ.K :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

def HorizontalSubdivision.processMean (Q : HorizontalSubdivision) : ℝ :=
  letI : NeZero Q.length := ⟨Q.length_ne⟩
  avg (Choices.wθ Q.length Q.params.δK) (fun ω =>
    Hsum (hyp_A (fam Q.M Q.seg Q.params Q.length ω) rfl Q.A_ge_one) Q.length)

theorem HorizontalSubdivision.conditionalH_eq (Q : HorizontalSubdivision) :
    Q.conditionalH = Q.processMean := by
  have : NeZero Q.length := ⟨Q.length_ne⟩
  unfold conditionalH processMean Packing.avg
  refine Finset.sum_congr rfl fun ω _ => congrArg (Choices.wθ Q.length Q.params.δK ω * ·) ?_
  exact Proc.subdivision_Hsum (hyp_A (fam Q.M Q.seg Q.params Q.length ω) rfl Q.A_ge_one) Q.length

theorem HorizontalSubdivision.H_eq_process (Q : HorizontalSubdivision) :
    Q.H = tailMean fun t : Tail Q.length => (Q.withTail t).processMean := by
  unfold H
  simp_rw [HorizontalSubdivision.conditionalH_eq]

def HorizontalSubdivision.Ncal (Q : HorizontalSubdivision) : ℝ :=
  Q.M.L2 / Q.seg.K

def HorizontalSubdivision.WStar (Q : HorizontalSubdivision) : ℝ :=
  Rectangles.Dbar Q.params.δK Q.params.nR * Q.Ncal

def HorizontalSubdivision.Nsel (Q : HorizontalSubdivision) : ℝ :=
  Q.M.flagTree.E (Q.M.nsel Q.seg.lam0 Q.seg.α Q.seg.γ Q.seg.r0 Q.seg.K Q.seg.B
    Q.seg.g1 Q.seg.Lam Q.seg.o)

def HorizontalSubdivisionFamily.Nsel (Q : HorizontalSubdivisionFamily) : ℝ :=
  (∑ o, (Q.subdivisions o).Nsel) / Q.K

end Prop3_8
end Halving
