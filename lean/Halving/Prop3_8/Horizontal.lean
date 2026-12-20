module

public import Halving.Process.Tail
public import Halving.Process.RandomChoices
public import Halving.PaperSegments.Defs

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

def jA (A : ℝ) : ℕ := ⌈Real.logb 2 A⌉₊ + 2

def canonicalLength (M : TreeModel) (σ : SegPar) : ℕ :=
  (univ.sup fun g : M.Φ => (pth M σ g).nM) + 1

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

structure HorizontalSubdivision where
  M : TreeModel
  seg : SegPar
  params : Params
  length : ℕ
  length_ne : length ≠ 0
  A_ge_one : 1 ≤ params.A

def HorizontalSubdivision.conditionalH (Q : HorizontalSubdivision) : ℝ :=
  letI : NeZero Q.length := ⟨Q.length_ne⟩
  avg (Choices.wθ Q.length Q.params.δK) (fun ω =>
    Hsum (hyp_A (fam Q.M Q.seg Q.params Q.length ω) rfl Q.A_ge_one) Q.length)

def HorizontalSubdivision.withTail (Q : HorizontalSubdivision) (t : Tail Q.length) : HorizontalSubdivision :=
  { Q with params := { Q.params with tail := fun l => if h : l < Q.length then t ⟨l, h⟩ else 0 } }

def HorizontalSubdivision.H (Q : HorizontalSubdivision) : ℝ :=
  tailMean fun t : Tail Q.length => (Q.withTail t).conditionalH

def HorizontalSubdivision.Ncal (Q : HorizontalSubdivision) : ℝ :=
  Q.M.L2 / Q.seg.K

def HorizontalSubdivision.WStar (Q : HorizontalSubdivision) : ℝ :=
  Rectangles.Dbar Q.params.δK Q.params.nR * Q.Ncal

def HorizontalSubdivision.Nsel (Q : HorizontalSubdivision) : ℝ :=
  Q.M.T.E (Q.M.nsel Q.seg.lam0 Q.seg.α Q.seg.γ Q.seg.r0 Q.seg.K Q.seg.B
    Q.seg.g1 Q.seg.Lam Q.seg.o)

structure HorizontalSlopeFamily where
  lam0 : ℝ
  α : ℝ
  γ : ℝ
  g0 : ℝ
  g : ℝ
  Λ0 : ℝ
  r0 : ℕ
  models : ℕ → TreeModel
  indices : ℕ → ℕ

def HorizontalSlopeFamily.valid (F : HorizontalSlopeFamily) : Prop :=
  0 < F.g0 ∧ StrictMono F.indices ∧ 0 < F.lam0 ∧ F.lam0 < 1 ∧
  0 < F.α ∧ F.α ≤ 1 / 2 ∧ 0 < F.γ ∧ F.γ < 1 ∧ 1 ≤ F.r0 ∧
  0 < F.g ∧ F.g < 1 ∧ 1 ≤ F.Λ0 ∧
  (∀ᶠ m in atTop, (F.models m).F.m = F.indices m ∧ (F.models m).N = (F.indices m) ^ 10) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
    (F.indices m : ℝ) ^ (-(dExp + ε)) ≤ (F.models m).F.b ∧
    (F.models m).F.b ≤ (F.indices m : ℝ) ^ (-(dExp - ε))) ∧
  (∀ᶠ B : ℕ in atTop, ∀ᶠ K : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    let M := F.models m
    0 < K ∧
    (F.g0 * (M.L2 / K) ≤ (∑ o ∈ range K, M.T.E (fun f =>
      ((selectedSegmentEnds M ⟨F.lam0, F.α, F.γ, F.r0, K, B, F.g, F.Λ0, o⟩ f).card : ℝ))) / K) ∧
    ∀ o < K, SegmentSelectionProperties M ⟨F.lam0, F.α, F.γ, F.r0, K, B, F.g, F.Λ0, o⟩)

structure HorizontalSubdivisionFamily where
  M : TreeModel
  K : ℕ
  δ : ℝ
  R : ℕ
  subdivisions : Fin K → HorizontalSubdivision

def HorizontalSubdivisionFamily.H (Q : HorizontalSubdivisionFamily) : ℝ :=
  (∑ o, (Q.subdivisions o).H) / Q.K

def HorizontalSubdivisionFamily.Ncal (Q : HorizontalSubdivisionFamily) : ℝ :=
  Q.M.L2 / Q.K

def HorizontalSubdivisionFamily.WStar (Q : HorizontalSubdivisionFamily) : ℝ :=
  Rectangles.Dbar (Q.δ * Q.K) Q.R * Q.Ncal

def HorizontalSubdivisionFamily.Nsel (Q : HorizontalSubdivisionFamily) : ℝ :=
  (∑ o, (Q.subdivisions o).Nsel) / Q.K

def paperSubdivision (F : HorizontalSlopeFamily) (C A : ℝ) (hA : 1 ≤ A) (κ : ℝ)
    (B : ℕ) (δ : ℝ) (R K m : ℕ) : HorizontalSubdivisionFamily where
  M := F.models m
  K := K
  δ := δ
  R := R
  subdivisions := fun o =>
    let M := F.models m
    let σ : SegPar := ⟨F.lam0, F.α, F.γ, F.r0, K, B, F.g, F.Λ0, o⟩
    { M := M
      seg := σ
      params := ⟨A, C, jA A, δ * K, R, 0, κ, 0⟩
      length := canonicalLength M σ
      length_ne := Nat.succ_ne_zero _
      A_ge_one := hA }

end Prop3_8
end Halving
