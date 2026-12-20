module

public import Halving.Prop3_8
public import Halving.Process.TreeInputGood

@[expose] public section

noncomputable section

open Filter

namespace Halving

open Prop3_8

theorem paper_horizontal_estimates (hd : dExp < 1) (F : HorizontalSlopeFamily) (hF : F.valid)
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ : ζ < (1 - dExp) * F.g0 / 10) :
    ∃ C₀ : ℝ, 4 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ A₀ : ℝ, ∃ hA₀ : 1 ≤ A₀, ∀ A : ℝ, ∀ hA : A₀ ≤ A,
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1 / 2 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
    1 ≤ Rectangles.Dh (δ * K) (R - 1) ∧
    ∀ᶠ m in atTop,
      let Q := paperSubdivision F C A (hA₀.trans hA) κ B δ R K m
      0 < Q.WStar ∧ (1 - dExp) * F.g0 / 2 * Q.WStar ≤ Q.H ∧ Q.H ≤ ζ * Q.WStar :=
  horizontal_bounds_of hd TreeInput.hGood_holds depth_holds nextSeg_holds
    rpos_holds paths_holds l62_holds near_holds ev_holds F hF ζ hζ0 hζ

theorem paper_prop3_6 (hd : dExp < 1) (F : HorizontalSlopeFamily) (hF : F.valid)
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ : ζ < (1 - dExp) * F.g0 / 10) :
    ∃ C₀ : ℝ, 4 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ A₀ : ℝ, ∃ hA₀ : 1 ≤ A₀, ∀ A : ℝ, ∀ hA : A₀ ≤ A,
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1 / 2 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
    1 ≤ Rectangles.Dh (δ * K) (R - 1) ∧
    ∀ᶠ m in atTop,
      let Q := paperSubdivision F C A (hA₀.trans hA) κ B δ R K m
      0 < Q.WStar ∧ (1 - dExp) * F.g0 / 2 * Q.WStar ≤ Q.H := by
  obtain ⟨C₀, hC₀, hC⟩ := paper_horizontal_estimates hd F hF ζ hζ0 hζ
  refine ⟨C₀, hC₀, fun C hC' => ?_⟩
  obtain ⟨A₀, hA₀, hA⟩ := hC C hC'
  refine ⟨A₀, hA₀, fun A hA' => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ₀', hκ⟩ := hA A hA'
  refine ⟨κ₀, hκ₀, hκ₀', fun κ hκ1 hκ2 => ?_⟩
  obtain ⟨B₀, hB⟩ := hκ κ hκ1 hκ2
  refine ⟨B₀, fun B hB' => ?_⟩
  obtain ⟨δ₀, hδ₀, hδ⟩ := hB B hB'
  refine ⟨δ₀, hδ₀, fun δ hδ1 hδ2 => ?_⟩
  obtain ⟨R₀, hR₀, hR⟩ := hδ δ hδ1 hδ2
  refine ⟨R₀, hR₀, fun R hR' => ?_⟩
  obtain ⟨K₀, hK₀, hK⟩ := hR R hR'
  refine ⟨K₀, hK₀, fun K hK' => ?_⟩
  obtain ⟨hD, he⟩ := hK K hK'
  refine ⟨hD, ?_⟩
  filter_upwards [he] with m hm
  obtain ⟨hw, hl, -⟩ := hm
  exact ⟨hw, hl⟩

theorem paper_prop3_7 (hd : dExp < 1) (F : HorizontalSlopeFamily) (hF : F.valid)
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ : ζ < (1 - dExp) * F.g0 / 10) :
    ∃ C₀ : ℝ, 4 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ A₀ : ℝ, ∃ hA₀ : 1 ≤ A₀, ∀ A : ℝ, ∀ hA : A₀ ≤ A,
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1 / 2 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
    1 ≤ Rectangles.Dh (δ * K) (R - 1) ∧
    ∀ᶠ m in atTop,
      let Q := paperSubdivision F C A (hA₀.trans hA) κ B δ R K m
      0 < Q.WStar ∧ Q.H ≤ ζ * Q.WStar := by
  obtain ⟨C₀, hC₀, hC⟩ := paper_horizontal_estimates hd F hF ζ hζ0 hζ
  refine ⟨C₀, hC₀, fun C hC' => ?_⟩
  obtain ⟨A₀, hA₀, hA⟩ := hC C hC'
  refine ⟨A₀, hA₀, fun A hA' => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ₀', hκ⟩ := hA A hA'
  refine ⟨κ₀, hκ₀, hκ₀', fun κ hκ1 hκ2 => ?_⟩
  obtain ⟨B₀, hB⟩ := hκ κ hκ1 hκ2
  refine ⟨B₀, fun B hB' => ?_⟩
  obtain ⟨δ₀, hδ₀, hδ⟩ := hB B hB'
  refine ⟨δ₀, hδ₀, fun δ hδ1 hδ2 => ?_⟩
  obtain ⟨R₀, hR₀, hR⟩ := hδ δ hδ1 hδ2
  refine ⟨R₀, hR₀, fun R hR' => ?_⟩
  obtain ⟨K₀, hK₀, hK⟩ := hR R hR'
  refine ⟨K₀, hK₀, fun K hK' => ?_⟩
  obtain ⟨hD, he⟩ := hK K hK'
  refine ⟨hD, ?_⟩
  filter_upwards [he] with m hm
  obtain ⟨hw, -, hu⟩ := hm
  exact ⟨hw, hu⟩

end Halving
