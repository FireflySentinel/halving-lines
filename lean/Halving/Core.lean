module

public import Halving.Sweep
public import Halving.Core.DFun
public import Halving.Core.DExp
public import Halving.Core.Power
public import Halving.Core.Lemma2_2
public import Halving.Core.Lemma4_1
public import Halving.PaperSegments
public import Halving.PaperHorizontal

@[expose] public section

open Filter

namespace Halving

theorem Proof.dExp_eq_one : dExp = 1 := by
  by_contra hne
  have hd : dExp < 1 := lt_of_le_of_ne dExp_le_one hne
  obtain ⟨Nf, Fw, hFev, hFb⟩ := Proof.paper_windows
  obtain ⟨lam0, α, γ, g0, g, Λ, r, hlam0, hlam01, hα0, hα1, hγ0, hγ1, hr2,
    hg0, hg, hg1, hΛ, φ, θ, hφMono, hφ, B0, hB⟩ :=
    Proof.paper_segments hd Nf Fw
      (hFev.mono fun m h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) hFb
  let M : ℕ → SlopeTree.TreeModel := fun m =>
    ⟨Nf (φ m), Fw (φ m), (hφ m).2.2.1, θ m, (hφ m).2.2.2.1,
      (hφ m).2.2.2.2.1, (hφ m).2.2.2.2.2.1, (hφ m).2.2.2.2.2.2⟩
  let F : Prop3_8.HorizontalSlopeFamily := ⟨lam0, α, γ, g0, g, Λ, r - 1, M, φ⟩
  have hr0 : 1 ≤ r - 1 := by omega
  have hF : F.valid := by
    refine ⟨hg0, hφMono, hlam0, hlam01, hα0, hα1, hγ0, hγ1, hr0, hg, hg1, hΛ,
      Eventually.of_forall fun m => ⟨(hφ m).1, (hφ m).2.1⟩,
      fun ε hε => hφMono.tendsto_atTop.eventually (hFb ε hε), ?_⟩
    filter_upwards [eventually_ge_atTop B0] with B hB'
    obtain ⟨K0, hK⟩ := hB B hB'
    filter_upwards [eventually_ge_atTop K0] with K hK'
    obtain ⟨m0, hm⟩ := hK K hK'
    filter_upwards [eventually_ge_atTop m0] with m hm'
    exact hm m hm'
  let ζ := (1 - dExp) * F.g0 / 20
  have hp : 0 < (1 - dExp) * F.g0 := mul_pos (by linarith) hF.1
  have hζ0 : 0 < ζ := by dsimp [ζ]; linarith
  have hζ : ζ < (1 - dExp) * F.g0 / 10 := by dsimp [ζ]; linarith
  obtain ⟨C₀, -, hC⟩ := Proof.paper_horizontal_estimates hd F hF ζ hζ0 hζ
  obtain ⟨A₀, hA₀, hA⟩ := hC C₀ le_rfl
  obtain ⟨κ₀, hκ₀, -, hκ⟩ := hA A₀ le_rfl
  obtain ⟨B₀, hB₀⟩ := hκ κ₀ hκ₀ le_rfl
  obtain ⟨δ₀, hδ₀, hδ⟩ := hB₀ B₀ le_rfl
  obtain ⟨R₀, -, hR⟩ := hδ δ₀ hδ₀ le_rfl
  obtain ⟨q₀, hq₀, hq⟩ := hR R₀ le_rfl
  obtain ⟨K₀, -, hK⟩ := hq q₀ hq₀ le_rfl
  obtain ⟨-, he⟩ := hK K₀ le_rfl
  obtain ⟨m, hW, hLow, hUp⟩ := he.exists
  have hlt := mul_lt_mul_of_pos_right (show ζ < (1 - dExp) * F.g0 / 2 by dsimp [ζ]; linarith) hW
  exact (not_lt_of_ge (hLow.trans hUp)) hlt

theorem core : ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, 2 ≤ l ∧ A l ≤ (l : ℝ) ^ (-(1 - ε)) :=
  core_of_dExp_eq_one Proof.dExp_eq_one

end Halving
