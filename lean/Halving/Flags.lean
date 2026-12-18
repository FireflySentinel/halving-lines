module

public import Halving.Flags.Defs
public import Halving.Flags.Num
public import Halving.Flags.Basic
public import Halving.Flags.AuxSystem
public import Halving.Flags.Lemma5_2
public import Halving.Flags.Lemma5_2Eq5_2
public import Halving.Flags.TopSets
public import Halving.Flags.Perturb
public import Halving.Flags.Generic
public import Halving.Flags.Intervals
public import Halving.Flags.Sampling
public import Halving.Flags.Lemma3_2

@[expose] public section

namespace Halving.Flags

open Filter

theorem lemma3_2_lemma5_2_eq5_2 {p : ℝ} (hp : 1 < p) (h4 : Prop_eq2_1 p)
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∃ β, DVal m β ∧ (m : ℝ) ^ (-(1 / p + ε)) ≤ β)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ β, DVal m β → β ≤ (m : ℝ) ^ (-(1 / p - ε))) :
    ∃ (Nf : ℕ → ℕ) (F : ∀ m, FlagSetup (Nf m)),
      (∀ᶠ m : ℕ in atTop, (F m).m = m ∧ m ^ 10 ≤ Nf m ∧ Nf m ≤ 2 * m ^ 10 ∧
        PairGeneric (F m).x (F m).y ∧ (∀ i, 0 < (F m).x i ∧ (F m).x i < 1) ∧
        (∀ j ≤ (F m).T, 0 < (F m).σ j ∧ (F m).σ j < 1)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
        (m : ℝ) ^ (-(1 / p + ε)) ≤ (F m).b ∧ (F m).b ≤ (m : ℝ) ^ (-(1 / p - ε))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ (I : Set ℝ), I.OrdConnected →
        ∀ (U : Finset (Fin (Nf m))) (E : Finset (ℕ × Fin (Nf m))),
        (∀ f ∈ E, f ∈ (F m).flags → (F m).flagSlope f ∈ I ∧ f.2 ∈ U) → 0 < (F m).prob E →
        -Real.logb 2 ((F m).r I U) ≤ (1 / p) * (-Real.logb 2 ((F m).prob E)) +
          (1 - 1 / p) * max (-Real.logb 2 ((F m).prob E) - Real.logb 2 m) 0 +
            ε * Real.logb 2 m) := by
  have hd1 : 1 / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  obtain ⟨Nf, F, h1, h2⟩ := lemma3_2 (1 / p) hd1 hlow hup
  refine ⟨Nf, F, h1, h2, lemma5_2_eq5_2 hp h4 Nf F (h1.mono fun m h => h.1)
    (fun ε hε => (h2 ε hε).mono fun m h => h.1)⟩

end Halving.Flags
