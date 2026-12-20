module

public import Halving.Flags.Lemma3_2
public import Halving.Process.TreeInput
public import Halving.SlopeTree.Geom

@[expose] public section

namespace Halving

open Finset Real Filter Flags Segments SlopeTree TreeInput
open scoped Classical

noncomputable section

theorem selectedSegmentEnds_congr (M : TreeModel) (σ : SegPar) {f f' : M.Φ} {p : ℕ}
    (hp : M.pt f' = M.pt f) (hc : M.flagTree.key p f' = M.flagTree.key p f) :
    p ∈ selectedSegmentEnds M σ f' ↔ p ∈ selectedSegmentEnds M σ f := by
  have hmem : f' ∈ M.flagTree.cellP M.pt p f := (M.flagTree.mem_cellP M.pt).2 ⟨hp, hc⟩
  have hS := M.flagTree.sel_congr M.pt M.stop M.isStop σ.lam0 (M.good σ.lam0 σ.α σ.γ σ.r0)
    (fun i w w' h => M.flagTree.goodAt_congr M.pt σ.lam0 σ.α σ.γ σ.r0 h) hmem
    σ.K σ.B σ.g1 (nuOf σ.α σ.g1) σ.Lam
  have hmc := M.flagTree.mc_congr M.stop σ.lam0 (M.good σ.lam0 σ.α σ.γ σ.r0) hc (i := p) (Nat.le_succ p)
  have hs := M.isStop p f f' hc
  unfold selectedSegmentEnds
  simp only [mem_filter, mem_range]
  exact and_congr hs (and_congr hS (by rw [show (pth M σ f').mc p = (pth M σ f).mc p from hmc]))

theorem segmentInformation_eq_sum (M : TreeModel) (f : M.Φ) {a p : ℕ} (hap : a ≤ p) :
    segmentInformation M f a p = ∑ i ∈ Ico a p, M.flagTree.J i f := by
  change -Real.logb 2 (M.flagTree.cmP FlagTree.triv p f / M.flagTree.cmP FlagTree.triv a f) = _
  rw [Real.logb_div (M.flagTree.cmP_pos FlagTree.triv p f).ne' (M.flagTree.cmP_pos FlagTree.triv a f).ne']
  have ha := M.flagTree.sum_infoP FlagTree.triv a f
  have hp := M.flagTree.sum_infoP FlagTree.triv p f
  have hsum := Finset.sum_range_add_sum_Ico (fun i => M.flagTree.J i f) hap
  change (∑ i ∈ range a, M.flagTree.J i f) = _ at ha
  change (∑ i ∈ range p, M.flagTree.J i f) = _ at hp
  linarith

theorem selectedSegmentEnds_properties (M : TreeModel) (σ : SegPar) (hK : 0 < σ.K)
    (f : M.Φ) (p : ℕ) (hp : p ∈ selectedSegmentEnds M σ f) :
    ∃ l : ℕ, 1 ≤ l ∧ dpt M σ (l + 1) f = p ∧ dpt M σ l f < p ∧
      p < M.stop f ∧
      ((Ico (dpt M σ l f) p).filter fun i => σ.lam0 ≤ M.flagTree.sb i f).card = σ.K ∧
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
                ∀ t ∈ F, ¬ (t ≤ i ∧ i < t + σ.B)).card : ℝ) := by
  set D := pth M σ f with hD
  obtain ⟨_, ⟨hpn, hgp, hmc, hgood, hinfo, hcov⟩, hmod⟩ := mem_filter.1 hp
  change p < M.stop f at hpn
  change D.good p at hgp
  change σ.K + 1 ≤ D.mc p at hmc
  change (D.mc p - 1) % σ.K = σ.o at hmod
  have hl : 1 ≤ (D.mc p - 1) / σ.K := (Nat.le_div_iff_mul_le hK).2 (by omega)
  set l := (D.mc p - 1) / σ.K with hL
  have hdm := Nat.mod_add_div (D.mc p - 1) σ.K
  rw [hmod, ← hL] at hdm
  have hb : bM σ.o σ.K (l + 1) = D.mc p + 1 := by
    rw [bM_succ, mul_comm l σ.K]
    omega
  have hmaj : D.maj p := hgp.1
  have hend : dpt M σ (l + 1) f = p := dpt_eq_of_maj hpn hmaj hb.symm
  set a := dpt M σ l f with ha
  have hap : a ≤ p := by rw [← hend]; exact dpt_mono l f
  have hlb : 1 ≤ bM σ.o σ.K l := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    rw [hj, bM_succ]; omega
  have hamaj := dpt_maj (σ := σ) (l := l) (g := f) hlb (hap.trans_lt hpn)
  change D.maj a ∧ D.mc a + 1 = bM σ.o σ.K l at hamaj
  have he : bM σ.o σ.K (l + 1) = bM σ.o σ.K l + σ.K := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    rw [hj]
    exact bM_succ_succ _ _ _
  have hdiff : D.mc p = D.mc a + σ.K := by omega
  have halt : a < p := by
    by_contra h
    have : a = p := by omega
    rw [this] at hdiff
    omega
  have hitv : D.itv σ.K p = Ico a p := by
    ext i
    rw [D.mem_itv, mem_Ico]
    constructor
    · intro ⟨hi, hm⟩
      refine ⟨?_, hi⟩
      by_contra hn
      have hm' := D.mc_mono (show i + 1 ≤ a by omega)
      omega
    · intro ⟨hi, hj⟩
      refine ⟨hj, ?_⟩
      have hm' := D.mc_mono (show a + 1 ≤ i + 1 by omega)
      rw [D.mc_succ_of_maj hamaj.1] at hm'
      omega
  have hcard := D.card_maj_Ico hap
  rw [hdiff, Nat.add_sub_cancel_left] at hcard
  have hsum : D.itvInfo σ.K p = segmentInformation M f a p := by
    rw [PathData.itvInfo, hitv, segmentInformation_eq_sum M f hap]
    rfl
  have hnonneg : 0 ≤ segmentInformation M f a p := by
    rw [segmentInformation_eq_sum M f hap]
    exact sum_nonneg fun i _ => M.flagTree.infoP_nonneg FlagTree.triv i f
  refine ⟨l, hl, hend, halt, hpn, hcard, hgp, ?_, hnonneg, ?_, ?_⟩
  · change σ.g1 * σ.K ≤ (((D.itv σ.K p).filter D.good).card : ℝ) at hgood
    rw [hitv] at hgood
    exact hgood
  · change D.itvInfo σ.K p ≤ σ.Lam * σ.K at hinfo
    rwa [hsum] at hinfo
  · intro F hF hdisj
    change D.Cover σ.K σ.B (nuOf σ.α σ.g1) σ.Lam p at hcov
    unfold PathData.Cover at hcov
    have hb := hcov F (by rwa [hitv]) hdisj
    rw [hsum, PathData.uncov, hitv] at hb
    exact hb

theorem paper_windows :
    ∃ (Nf : ℕ → ℕ) (F : ∀ m, FlagSetup (Nf m)),
      (∀ᶠ m : ℕ in atTop, (F m).m = m ∧ Nf m = m ^ 10 ∧
        PairGeneric (F m).x (F m).y ∧ (∀ i, 0 < (F m).x i ∧ (F m).x i < 1) ∧
        (∀ j ≤ (F m).T, 0 < (F m).σ j ∧ (F m).σ j < 1) ∧ (F m).toStepSys.FullSweep) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
        (m : ℝ) ^ (-(dExp + ε)) ≤ (F m).b ∧ (F m).b ≤ (m : ℝ) ^ (-(dExp - ε))) :=
  Flags.lemma3_2_exact dExp dExp_le_one hlow_dExp hup_dExp

theorem selection_of_count (M : TreeModel) {lam0 α γ g0 g Λ : ℝ} {r K B : ℕ}
    (hK : 0 < K) (hcount : g0 * M.L2 ≤ ∑ o ∈ range K, M.flagTree.E (M.nsel lam0 α γ r K B g Λ o)) :
    0 < K ∧
    (g0 * (M.L2 / K) ≤ (∑ o ∈ range K, M.flagTree.E (fun f =>
      ((selectedSegmentEnds M ⟨lam0, α, γ, r, K, B, g, Λ, o⟩ f).card : ℝ))) / K) ∧
    ∀ o < K, SegmentSelectionProperties M ⟨lam0, α, γ, r, K, B, g, Λ, o⟩ := by
  refine ⟨hK, ?_, fun o _ => ⟨fun f f' p hp hc =>
    selectedSegmentEnds_congr _ _ hp hc, fun f p hp => selectedSegmentEnds_properties _ _ hK f p hp⟩⟩
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact hcount

theorem paper_segments (hd : dExp < 1)
    (Nf : ℕ → ℕ) (F : ∀ m, FlagSetup (Nf m))
    (hF : ∀ᶠ m : ℕ in atTop, (F m).m = m ∧ Nf m = m ^ 10 ∧
      PairGeneric (F m).x (F m).y ∧ (∀ i, 0 < (F m).x i ∧ (F m).x i < 1) ∧
      (∀ j ≤ (F m).T, 0 < (F m).σ j ∧ (F m).σ j < 1))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ (-(dExp + ε)) ≤ (F m).b ∧ (F m).b ≤ (m : ℝ) ^ (-(dExp - ε))) :
    ∃ (lam0 α γ g0 g Λ : ℝ) (r : ℕ),
      0 < lam0 ∧ lam0 < 1 ∧ 0 < α ∧ α ≤ 1 / 2 ∧ 0 < γ ∧ γ < 1 ∧ 2 ≤ r ∧
      0 < g0 ∧ 0 < g ∧ g < 1 ∧ 1 ≤ Λ ∧
      ∃ (φ : ℕ → ℕ) (θ : ℕ → ℝ), StrictMono φ ∧
        ∃ (hφ : ∀ m, (F (φ m)).m = φ m ∧ Nf (φ m) = (φ m) ^ 10 ∧
          0 < (F (φ m)).m ∧ RootOK (F (φ m)) (θ m) ∧
          PairGeneric (F (φ m)).x (F (φ m)).y ∧
          (∀ i, 0 < (F (φ m)).x i ∧ (F (φ m)).x i < 1) ∧
          (∀ j ≤ (F (φ m)).T, 0 < (F (φ m)).σ j ∧ (F (φ m)).σ j < 1)),
          let M : ℕ → TreeModel := fun m =>
            ⟨Nf (φ m), F (φ m), (hφ m).2.2.1, θ m, (hφ m).2.2.2.1,
              (hφ m).2.2.2.2.1, (hφ m).2.2.2.2.2.1, (hφ m).2.2.2.2.2.2⟩
          ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K →
            ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
              0 < K ∧
              (g0 * ((M m).L2 / K) ≤
                (∑ o ∈ range K, (M m).T.E (fun f =>
                  ((selectedSegmentEnds (M m) ⟨lam0, α, γ, r - 1, K, B, g, Λ, o⟩ f).card : ℝ))) / K) ∧
              ∀ o < K, SegmentSelectionProperties (M m) ⟨lam0, α, γ, r - 1, K, B, g, Λ, o⟩ := by
  obtain ⟨CA, CI, CL, hCL, hG⟩ := geomHyp_holds
  obtain ⟨lam0, α, γ, g0, g, Λ, r0, hl0, hl1, ha0, hγ0, hg0, hg, ha1, hγ1, hr0,
    hg1, hΛ, φ, θ, hφmono, hφ, B0, hB⟩ := treeModels_of_windows hd hCL hG Nf F hF hw
  refine ⟨lam0, α, γ, g0, g, Λ, r0 + 1, hl0, hl1, ha0, ha1, hγ0, hγ1, by omega,
    hg0, hg, hg1, hΛ, φ, θ, hφmono, hφ, B0, ?_⟩
  intro B hB'
  obtain ⟨K0, hK⟩ := hB B hB'
  refine ⟨K0, fun K hK' => ?_⟩
  obtain ⟨m0, hm0⟩ := hK K hK'
  refine ⟨m0, fun m hm => ?_⟩
  obtain ⟨hKpos, hsum⟩ := hm0 m hm
  exact selection_of_count _ hKpos hsum

end

end Halving
