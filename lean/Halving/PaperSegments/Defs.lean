module

public import Halving.Process.TreeInput

@[expose] public section

namespace Halving

open Finset Real Filter Flags Segments SlopeTree TreeInput
open scoped Classical

noncomputable section

def selectedSegmentEnds (M : TreeModel) (σ : SegPar) (f : M.Φ) : Finset ℕ :=
  (range (M.stop f)).filter fun p =>
    (pth M σ f).Sel σ.K σ.B σ.g1 (nuOf σ.α σ.g1) σ.Lam p ∧
      ((pth M σ f).mc p - 1) % σ.K = σ.o

def segmentInformation (M : TreeModel) (f : M.Φ) (a p : ℕ) : ℝ :=
  -Real.logb 2 (M.T.cm p f / M.T.cm a f)

def paperGoodPosition (M : TreeModel) (σ : SegPar) (i : ℕ) (f : M.Φ) : Prop :=
  σ.lam0 ≤ M.T.sb i f ∧ ∃ kL kR : ℤ,
    kL / 2 ^ σ.r0 = 2 * M.T.key i f ∧ kR / 2 ^ σ.r0 = 2 * M.T.key i f + 1 ∧
    σ.α * M.T.cmP M.pt i f ≤ M.T.mass ((M.T.cellP M.pt i f).filter fun f' =>
      M.T.key (i + 1 + σ.r0) f' = kL) ∧
    σ.α * M.T.cmP M.pt i f ≤ M.T.mass ((M.T.cellP M.pt i f).filter fun f' =>
      M.T.key (i + 1 + σ.r0) f' = kR) ∧
    σ.γ * (2 : ℝ) ^ (σ.r0 + 1) ≤ (kR : ℝ) - kL - 1

def SegmentSelectionProperties (M : TreeModel) (σ : SegPar) : Prop :=
    (∀ (f f' : M.Φ) (p : ℕ), M.pt f' = M.pt f → M.T.key p f' = M.T.key p f →
      (p ∈ selectedSegmentEnds M σ f' ↔ p ∈ selectedSegmentEnds M σ f)) ∧
    ∀ (f : M.Φ) (p : ℕ), p ∈ selectedSegmentEnds M σ f →
      ∃ l : ℕ, 1 ≤ l ∧ dpt M σ (l + 1) f = p ∧ dpt M σ l f < p ∧
        p < M.stop f ∧
        ((Ico (dpt M σ l f) p).filter fun i => σ.lam0 ≤ M.T.sb i f).card = σ.K ∧
        paperGoodPosition M σ p f ∧
        σ.g1 * σ.K ≤ (((Ico (dpt M σ l f) p).filter fun i =>
          paperGoodPosition M σ i f).card : ℝ) ∧
        0 ≤ segmentInformation M f (dpt M σ l f) p ∧
        segmentInformation M f (dpt M σ l f) p ≤ σ.Lam * σ.K ∧
        ∀ F : Finset ℕ,
          (∀ t ∈ F, ∀ i ∈ Ico t (t + σ.B), i ∈ Ico (dpt M σ l f) p) →
          (∀ t ∈ F, ∀ t' ∈ F, t < t' → t + σ.B ≤ t') →
          segmentInformation M f (dpt M σ l f) p ≤
            F.card * ((σ.B : ℝ) + 4 * Real.logb 2 σ.B) + nuOf σ.α σ.g1 * σ.K +
              σ.Lam * (((Ico (dpt M σ l f) p).filter fun i =>
                paperGoodPosition M σ i f ∧
                  ∀ t ∈ F, ¬ (t ≤ i ∧ i < t + σ.B)).card : ℝ)

end

end Halving
