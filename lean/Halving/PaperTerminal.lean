module

public import Halving.SlopeTree.Geom

@[expose] public section

namespace Halving

open Filter Topology SlopeTree Forks

theorem paper_cor4_3 (hd : dExp < 1) (M : ℕ → TreeModel)
    (hm : ∀ᶠ m : ℕ in atTop, (M m).F.m = m)
    (hN : ∀ᶠ m : ℕ in atTop, (M m).N = m ^ 10)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ (-(dExp + ε)) ≤ (M m).F.b ∧
      (M m).F.b ≤ (m : ℝ) ^ (-(dExp - ε))) :
    Tendsto (fun m : ℕ => (M m).stoppingEntropy / (M m).L2) atTop
      (𝓝 ((1 + dExp) / 2)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ((1 + dExp) / 2 - dExp - ε) * (M m).L2 ≤ (M m).stoppingConditionalEntropy := by
  have hd0 : 0 < dExp := by linarith [half_le_dExp]
  have hp : 1 < 1 / dExp := by rwa [lt_div_iff₀ hd0, one_mul]
  obtain ⟨CA, CI, CL, hCL, hG⟩ := geomHyp_holds
  have hlogev (L0 : ℝ) : ∀ᶠ m : ℕ in atTop, L0 ≤ Real.log m :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L0)
  have hbounds (η : ℝ) (hη : 0 < η) : ∀ᶠ m : ℕ in atTop,
      (M m).Θ ≤ (M m).stoppingEntropy ∧
      (M m).stoppingEntropy ≤ (M m).Θ + η * (M m).L2 ∧
      ((1 + dExp) / 2 - dExp - η) * (M m).L2 ≤ (M m).stoppingConditionalEntropy := by
    obtain ⟨δ, hδ, L0, hbnd⟩ := cor4_3_geom (1 / dExp) hp CA CI CL hCL hη
    simp only [one_div_one_div] at hbnd
    filter_upwards [hm, hN, hw δ hδ, hlogev L0, eventually_ge_atTop (2 : ℕ)] with m hFm hNm hwm hL hm2
    have hw' : ((M m).F.m : ℝ) ^ (-(dExp + δ)) ≤ (M m).F.b := by
      simpa only [hFm] using hwm.1
    have hNm' : (M m).N ≤ 2 * (M m).F.m ^ 10 := by rw [hFm, hNm]; omega
    have hFm2 : 2 ≤ (M m).F.m := by rwa [hFm]
    have hL' : L0 ≤ Real.log (M m).C.m := by
      change L0 ≤ Real.log (M m).F.m
      rwa [hFm]
    have h := (M m).cor4_3_bound hbnd
      (hG _ (M m).F (M m).hm (M m).θ (M m).hθ (M m).gen (M m).hx (M m).hσ)
      ((M m).log_inv_b_le hw') ((M m).log_card_le hNm' hFm2) hL'
    simpa only [(M m).E_J, (M m).E_infoP, TreeModel.stoppingEntropy_eq,
      TreeModel.stoppingConditionalEntropy_eq] using h
  refine ⟨tendsto_order.2 ⟨?_, ?_⟩, fun ε hε => (hbounds ε hε).mono (fun _ h => h.2.2)⟩
  · intro a ha
    filter_upwards [hbounds 1 one_pos, hm, eventually_ge_atTop (2 : ℕ)] with m h hFm hm2
    have hL : 0 < (M m).L2 := by
      have h1 := (M m).L2_ge_one (by rwa [hFm])
      linarith
    apply ha.trans_le
    rw [le_div_iff₀ hL]
    exact h.1
  · intro b hb
    let η : ℝ := (b - (1 + dExp) / 2) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    filter_upwards [hbounds η hη, hm, eventually_ge_atTop (2 : ℕ)] with m h hFm hm2
    have hL : 0 < (M m).L2 := by
      have h1 := (M m).L2_ge_one (by rwa [hFm])
      linarith
    rw [div_lt_iff₀ hL]
    refine h.2.1.trans_lt ?_
    have hηb : (1 + dExp) / 2 + η < b := by dsimp [η]; linarith
    calc (M m).Θ + η * (M m).L2 = ((1 + dExp) / 2 + η) * (M m).L2 := by
          unfold TreeModel.Θ
          ring
      _ < b * (M m).L2 := mul_lt_mul_of_pos_right hηb hL

end Halving
