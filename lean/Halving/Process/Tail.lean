module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal
namespace Halving.Process

abbrev Tail (n : ℕ) := Fin n → Fin 2 → ℝ

def tailLaw (n : ℕ) : Measure (Tail n) :=
  Measure.pi fun _ => Measure.pi fun _ => volume.restrict (Set.Ico (0 : ℝ) 1)

theorem tailLaw_univ (n : ℕ) : tailLaw n Set.univ = 1 := by
  let μ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ico]⟩
  change (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 2 => μ))) Set.univ = 1
  exact measure_univ

def tailMean {n : ℕ} (f : Tail n → ℝ) : ℝ :=
  (∫⁻ t, ENNReal.ofReal (f t) ∂tailLaw n).toReal

theorem tailMean_bounds {n : ℕ} {a b : ℝ} (hb : 0 ≤ b) (f : Tail n → ℝ)
    (h : ∀ t, a ≤ f t ∧ f t ≤ b) : a ≤ tailMean f ∧ tailMean f ≤ b := by
  have hl : ENNReal.ofReal a ≤ ∫⁻ t, ENNReal.ofReal (f t) ∂tailLaw n := by
    have H := lintegral_mono (μ := tailLaw n) (f := fun _ => ENNReal.ofReal a)
      (g := fun t => ENNReal.ofReal (f t)) (fun t => ENNReal.ofReal_le_ofReal (h t).1)
    simpa only [lintegral_const, tailLaw_univ, mul_one] using H
  have hu : (∫⁻ t, ENNReal.ofReal (f t) ∂tailLaw n) ≤ ENNReal.ofReal b := by
    have H := lintegral_mono (μ := tailLaw n) (f := fun t => ENNReal.ofReal (f t))
      (g := fun _ => ENNReal.ofReal b) (fun t => ENNReal.ofReal_le_ofReal (h t).2)
    simpa only [lintegral_const, tailLaw_univ, mul_one] using H
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  refine ⟨?_, (ENNReal.le_ofReal_iff_toReal_le hfin hb).mp hu⟩
  rcases le_total a 0 with ha | ha
  · exact ha.trans ENNReal.toReal_nonneg
  simpa only [tailMean, ENNReal.toReal_ofReal ha] using ENNReal.toReal_mono hfin hl

end Halving.Process
