import Halving.Flags.Critical
import Halving.BoundaryDiscrete
import Halving.SlopeTree.Config
import Halving.Forks

/-!
# The tree models: flags, slope tree, good positions, units and segments (§2.1, §4)

The objects are concrete, built from the flag setups
(`Flags.lemma2_4_lemma5_1_eq5_2`, with the hypotheses from §2 supplied by `Halving/Flags/Critical`):

* `TreeModel`: one setup `F : Flags.FlagSetup N` with a shift `θ` of the slope grid.  Its flags
  `Φ = Fl F` (equal weights), the point `pt` of a flag, the configuration `C` (`Forks.FlagConfig`), the
  flag tree `T` (`Segments.FlagTree`, keys `cidx θ i S`), the stopping level `stop` (the terminal cell `E`: first
  cell of mass `≤ m^{-a₀}`, `a₀ = (1 + d)/2`), `L2 = log₂ m`, `Θ = a₀ L2`.
* `TreeModel.good`, `TreeModel.path`, `TreeModel.nsel`: good positions (`Segments.FlagTree.GoodAt`), the path
  data (`Segments.FlagTree.pathOf`: greedy units from the major positions `sb ≥ λ₀`, ordinary positions
  `sb ≥ λ`), and the number of selected complete segments with offset `o`.
* `treeModels_exist`: the conclusion, in the order of the parameters of §4.3.

Explicit hypothesis: `GeomHyp` (the inputs `ActData`, `Lemma4_1Win`, `Lemma4_1Int` of `Forks.lemma4_2_geom`,
`cor4_3_geom` for the configuration of a setup).  (2.6) for discrete shifts is `eq2_6_untrunc_disc` of
`Halving/BoundaryDiscrete` (`eq2_6DiscHyp_holds`).
-/

namespace Halving.SlopeTree

open Finset Real Filter
open Halving.Flags Halving.Forks Halving.Segments
open scoped Classical

/-- The inputs of `Forks.lemma4_2_geom` and `cor4_3_geom` for the configuration of a setup: the
activity of slope intervals with (2.1) (`ActData`), and Lemma 4.1 in the forms `Lemma4_1Win`, `Lemma4_1Int`. -/
def GeomHyp (p : ℝ) (CA : ℝ → ℝ) (CI CL : ℝ → ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (F : FlagSetup N) (hm : 0 < F.m) (θ : ℝ) (hθ : RootOK F θ),
    PairGeneric F.x F.y → (∀ i, 0 < F.x i ∧ F.x i < 1) → (∀ j ≤ F.T, 0 < F.σ j ∧ F.σ j < 1) →
    ∃ G : ActData (cfg F hm θ hθ) p CA F.b,
      (cfg F hm θ hθ).Lemma4_1Win G.act F.b CL ∧ FlagConfig.Lemma4_1Int G.act CI

/-- (2.6) for discrete shifts, untruncated form (`Halving/BoundaryDiscrete`), in the form used by
`exists_good_shift`. -/
theorem eq2_6DiscHyp_holds : Eq2_6DiscHyp :=
  fun σ hσm hσ1 _ _ hκ0 hκ1 ω₀ z hzD _ _ hJ hz =>
    eq2_6_untrunc_disc σ hσm hσ1 hκ0 hκ1 ω₀ z hzD hJ hz

/-- A setup of §2.1 together with a shift of the slope grid. -/
structure TreeModel where
  N : ℕ
  F : FlagSetup N
  hm : 0 < F.m
  θ : ℝ
  hθ : RootOK F θ
  gen : PairGeneric F.x F.y
  hx : ∀ i, 0 < F.x i ∧ F.x i < 1
  hσ : ∀ j ≤ F.T, 0 < F.σ j ∧ F.σ j < 1

namespace TreeModel

variable (M : TreeModel)

/-- The flags (equally likely). -/
abbrev Φ : Type := Fl M.F

/-- The slope configuration (`Forks.FlagConfig`). -/
noncomputable def C : FlagConfig M.Φ := cfg M.F M.hm M.θ M.hθ

/-- The flag tree (`Segments.FlagTree`). -/
noncomputable def T : FlagTree M.Φ := tree M.C

/-- The point of a flag. -/
def pt : M.Φ → Fin M.N := ptF M.F

/-- `log₂ m`. -/
noncomputable def L2 : ℝ := Real.logb 2 M.F.m

/-- `Θ = a₀ log₂ m`, `a₀ = (1 + d)/2`. -/
noncomputable def Θ : ℝ := (1 + dExp) / 2 * M.L2

/-- The stopping threshold `m^{-a₀}` (in the form used in `Forks`). -/
noncomputable def thr : ℝ := Real.exp (-((1 + dExp) / 2 * Real.log M.F.m))

theorem card_Φ : Fintype.card M.Φ = M.F.m * M.F.c := card_Fl M.F

theorem card_pos : (0 : ℝ) < Fintype.card M.Φ := M.C.card_pos'

theorem m_pos : (0 : ℝ) < M.F.m := by exact_mod_cast M.hm

theorem L2_nonneg : 0 ≤ M.L2 :=
  Real.logb_nonneg one_lt_two (by exact_mod_cast M.hm)

theorem Θ_nonneg : 0 ≤ M.Θ := by
  unfold Θ
  have := M.L2_nonneg
  have h1 := half_le_dExp
  positivity

theorem thr_eq : M.thr = (2 : ℝ) ^ (-M.Θ) := by
  unfold thr Θ L2
  rw [Real.rpow_def_of_pos two_pos, Real.logb]
  congr 1
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

theorem hτ : 1 ≤ M.thr * Fintype.card M.Φ := by
  have hm1 : (1 : ℝ) ≤ M.F.m := by exact_mod_cast M.hm
  have hc1 : (1 : ℝ) ≤ M.F.c := by exact_mod_cast M.F.c_pos
  have hlog : 0 ≤ Real.log M.F.m := Real.log_nonneg hm1
  have ha0 : (1 + dExp) / 2 ≤ 1 := by linarith [dExp_le_one]
  have hm0 : (0 : ℝ) < M.F.m := by linarith
  have h1 : 1 / (M.F.m : ℝ) ≤ M.thr := by
    have e : 1 / (M.F.m : ℝ) = Real.exp (-Real.log M.F.m) := by
      rw [Real.exp_neg, Real.exp_log hm0, one_div]
    rw [e]
    unfold thr
    apply Real.exp_le_exp.2
    nlinarith
  have hthr0 : 0 ≤ M.thr := (Real.exp_pos _).le
  rw [card_Φ]; push_cast
  calc (1 : ℝ) = 1 / M.F.m * M.F.m := by field_simp
    _ ≤ M.thr * M.F.m := mul_le_mul_of_nonneg_right h1 hm0.le
    _ ≤ M.thr * (M.F.m * M.F.c) := by
      apply mul_le_mul_of_nonneg_left _ hthr0
      nlinarith

/-- The stopping level: the depth of the terminal cell `E`. -/
noncomputable def stop : M.Φ → ℕ := M.C.stopD M.hτ

theorem isStop : M.T.IsStop M.stop := SlopeTree.isStop M.C M.hτ

theorem hthr (f : M.Φ) (i : ℕ) (h : i < M.stop f) : (2 : ℝ) ^ (-M.Θ) < M.T.cm i f := by
  rw [← M.thr_eq]; exact lt_cmP_of_lt_stopD M.C M.hτ h

theorem key_floor (i : ℕ) (f : M.Φ) : M.T.key i f = ⌊xn M.C f * 2 ^ i⌋ := tree_key_floor M.C i f

theorem E_rare (l : ℝ) :
    M.T.E (fun f => ∑ i ∈ range (M.stop f), if M.T.sb i f < l then M.T.J i f else 0) =
      M.C.RR l M.thr / (Fintype.card M.Φ * Real.log 2) :=
  SlopeTree.E_rare M.C M.hτ l

theorem E_J : M.T.E (fun f => ∑ i ∈ range (M.stop f), M.T.J i f) =
    M.C.SE M.hτ / (Fintype.card M.Φ * Real.log 2) :=
  SlopeTree.E_J_eq M.C M.hτ

theorem E_infoP : M.T.E (fun f => ∑ i ∈ range (M.stop f), M.T.infoP M.pt i f) =
    M.C.SEP M.hτ M.pt / (Fintype.card M.Φ * Real.log 2) :=
  SlopeTree.E_infoP_eq M.C M.hτ M.pt

theorem b_pos : 0 < M.F.b := by
  unfold FlagSetup.b
  have h1 : (0 : ℝ) < M.F.c := by exact_mod_cast M.F.c_pos
  have h2 : (0 : ℝ) < M.N := by exact_mod_cast (M.F.c_pos.trans_le (c_le_N M.F M.hm))
  positivity

theorem log_card_le (hN : M.N ≤ 2 * M.F.m ^ 10) (hm2 : 2 ≤ M.F.m) :
    Real.log (Fintype.card M.Φ) ≤ 12 * Real.log M.C.m := by
  have hcN := c_le_N M.F M.hm
  have hcard : Fintype.card M.Φ ≤ M.F.m ^ 12 := by
    rw [card_Φ]
    calc M.F.m * M.F.c ≤ M.F.m * (2 * M.F.m ^ 10) := Nat.mul_le_mul_left _ (hcN.trans hN)
      _ = 2 * M.F.m ^ 11 := by ring
      _ ≤ M.F.m * M.F.m ^ 11 := Nat.mul_le_mul_right _ hm2
      _ = M.F.m ^ 12 := by ring
  have h1 : (Fintype.card M.Φ : ℝ) ≤ (M.F.m : ℝ) ^ 12 := by exact_mod_cast hcard
  calc Real.log (Fintype.card M.Φ) ≤ Real.log ((M.F.m : ℝ) ^ 12) :=
        Real.log_le_log M.card_pos h1
    _ = 12 * Real.log M.C.m := by rw [Real.log_pow]; rfl

theorem log_inv_b_le {δ : ℝ} (hb : (M.F.m : ℝ) ^ (-(dExp + δ)) ≤ M.F.b) :
    Real.log (1 / M.F.b) ≤ (dExp + δ) * Real.log M.C.m := by
  have hm0 := M.m_pos
  have h1 := Real.log_le_log (Real.rpow_pos_of_pos hm0 _) hb
  rw [Real.log_rpow hm0] at h1
  rw [one_div, Real.log_inv]
  show _ ≤ (dExp + δ) * Real.log M.F.m
  linarith

/-- Good positions (Lemma 4.4): `Segments.FlagTree.GoodAt` for the point labelling. -/
def good (lam0 α γ : ℝ) (r : ℕ) (i : ℕ) (f : M.Φ) : Prop := M.T.GoodAt M.pt lam0 α γ r i f

/-- The path data of a flag (§4.3): `Segments.FlagTree.pathOf`. -/
noncomputable def path (lam0 lam α γ : ℝ) (r : ℕ) (f : M.Φ) : PathData :=
  M.T.pathOf M.stop lam0 lam (M.good lam0 α γ r) f

/-- Number of selected complete segments `[j - K, j)` with `(j - 1) mod K = o` along the path of
`f` (the segment `l ≥ 1` is the units `[o + 1 + (l - 1)K, o + 1 + lK)`, selected iff
`Sel` at its end `j = o + 1 + lK`). -/
noncomputable def nsel (lam0 lam α γ : ℝ) (r K Q B : ℕ) (g1 e e' : ℝ) (o : ℕ) (f : M.Φ) : ℝ :=
  ((((Ico K (M.path lam0 lam α γ r f).nU).filter
    fun j => (j - 1) % K = o ∧ (M.path lam0 lam α γ r f).Sel K Q B g1 e e' j).card : ℕ) : ℝ)

end TreeModel


namespace TreeModel

variable (M : TreeModel)

theorem log_m_eq : Real.log M.C.m = M.L2 * Real.log 2 := by
  show Real.log M.F.m = Real.logb 2 M.F.m * Real.log 2
  unfold Real.logb
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

theorem L2_ge_one (hm2 : 2 ≤ M.F.m) : 1 ≤ M.L2 := by
  unfold L2
  rw [Real.le_logb_iff_rpow_le one_lt_two M.m_pos, Real.rpow_one]
  exact_mod_cast hm2

theorem Θ_pos (hm2 : 2 ≤ M.F.m) : 0 < M.Θ := by
  unfold Θ
  have := M.L2_ge_one hm2
  have h1 := half_le_dExp
  positivity

/-- (4.3) for the model, from `Forks.lemma4_2_geom` (written with `d = dExp`). -/
theorem rare_bound {CA : ℝ → ℝ} {CI CL : ℝ → ℕ → ℝ} {l l' δ L0 η : ℝ}
    (h6 : ∀ {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ) (b : ℝ)
      (G : ActData C (1 / dExp) CA b), 0 < b → C.Lemma4_1Win G.act b CL → FlagConfig.Lemma4_1Int G.act CI →
      Real.log (1 / b) ≤ (dExp + δ) * Real.log C.m →
      Real.log (Fintype.card Φ) ≤ 12 * Real.log C.m →
      L0 ≤ Real.log C.m →
      C.RR l (Real.exp (-((1 + dExp) / 2 * Real.log C.m))) ≤
        η * (Fintype.card Φ * Real.log C.m))
    (hgeo : ∃ G : ActData M.C (1 / dExp) CA M.F.b,
      M.C.Lemma4_1Win G.act M.F.b CL ∧ FlagConfig.Lemma4_1Int G.act CI)
    (hll : l' ≤ l)
    (hb : Real.log (1 / M.F.b) ≤ (dExp + δ) * Real.log M.C.m)
    (hN : Real.log (Fintype.card M.Φ) ≤ 12 * Real.log M.C.m) (hL0 : L0 ≤ Real.log M.C.m) :
    M.T.E (fun f => ∑ i ∈ range (M.stop f), if M.T.sb i f < l' then M.T.J i f else 0) ≤
      η * M.L2 := by
  obtain ⟨G, hW, hI⟩ := hgeo
  have h := h6 M.C M.F.b G M.b_pos hW hI hb hN hL0
  have hmono := M.C.RR_mono (τ := Real.exp (-((1 + dExp) / 2 * Real.log M.C.m))) hll
  rw [M.E_rare]
  have hthr : M.thr = Real.exp (-((1 + dExp) / 2 * Real.log M.C.m)) := rfl
  rw [hthr, div_le_iff₀ (mul_pos M.card_pos (Real.log_pos one_lt_two))]
  have e : η * ((Fintype.card M.Φ : ℝ) * Real.log M.C.m) =
      η * M.L2 * ((Fintype.card M.Φ : ℝ) * Real.log 2) := by rw [M.log_m_eq]; ring
  linarith

/-- Corollary 4.3 for the model, from `Forks.cor4_3_geom` (written with `d = dExp`), in bits:
`a₀ L ≤ H(E) ≤ a₀ L + η L`, `H(E | P) ≥ (a₀ - d - η) L`. -/
theorem cor4_3_bound {CA : ℝ → ℝ} {CI CL : ℝ → ℕ → ℝ} {δ L0 η : ℝ}
    (h17 : ∀ {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ) (b : ℝ)
      (G : ActData C (1 / dExp) CA b) (Np : ℕ) (pt : Φ → Fin Np), 0 < b →
      C.Lemma4_1Win G.act b CL → FlagConfig.Lemma4_1Int G.act CI →
      0 < Np → (∀ f g, C.win f = C.win g → pt f = pt g → f = g) → b = C.F / Np →
      Real.log (1 / b) ≤ (dExp + δ) * Real.log C.m →
      Real.log (Fintype.card Φ) ≤ 12 * Real.log C.m →
      L0 ≤ Real.log C.m →
      ∀ hτ : 1 ≤ Real.exp (-((1 + dExp) / 2 * Real.log C.m)) * Fintype.card Φ,
        (1 + dExp) / 2 * Real.log C.m * Fintype.card Φ ≤ C.SE hτ ∧
        C.SE hτ ≤ ((1 + dExp) / 2 + η) * Real.log C.m * Fintype.card Φ ∧
        ((1 + dExp) / 2 - dExp - η) * Real.log C.m * Fintype.card Φ ≤ C.SEP hτ pt)
    (hgeo : ∃ G : ActData M.C (1 / dExp) CA M.F.b,
      M.C.Lemma4_1Win G.act M.F.b CL ∧ FlagConfig.Lemma4_1Int G.act CI)
    (hb : Real.log (1 / M.F.b) ≤ (dExp + δ) * Real.log M.C.m)
    (hN : Real.log (Fintype.card M.Φ) ≤ 12 * Real.log M.C.m) (hL0 : L0 ≤ Real.log M.C.m) :
    M.Θ ≤ M.T.E (fun f => ∑ i ∈ range (M.stop f), M.T.J i f) ∧
      M.T.E (fun f => ∑ i ∈ range (M.stop f), M.T.J i f) ≤ M.Θ + η * M.L2 ∧
      ((1 + dExp) / 2 - dExp - η) * M.L2 ≤
        M.T.E (fun f => ∑ i ∈ range (M.stop f), M.T.infoP M.pt i f) := by
  obtain ⟨G, hW, hI⟩ := hgeo
  have hNp : 0 < M.N := M.F.c_pos.trans_le (c_le_N M.F M.hm)
  have h := h17 M.C M.F.b G M.N M.pt M.b_pos hW hI hNp (ptF_inj M.F M.hm M.θ M.hθ) rfl hb hN hL0
    M.hτ
  have hpos := mul_pos M.card_pos (Real.log_pos one_lt_two)
  obtain ⟨h1, h2, h3⟩ := h
  have hL := M.log_m_eq
  have e1 : (1 + dExp) / 2 * Real.log M.C.m * Fintype.card M.Φ =
      (1 + dExp) / 2 * M.L2 * (Fintype.card M.Φ * Real.log 2) := by rw [hL]; ring
  have e2 : ((1 + dExp) / 2 + η) * Real.log M.C.m * Fintype.card M.Φ =
      ((1 + dExp) / 2 * M.L2 + η * M.L2) * (Fintype.card M.Φ * Real.log 2) := by rw [hL]; ring
  have e3 : ((1 + dExp) / 2 - dExp - η) * Real.log M.C.m * Fintype.card M.Φ =
      ((1 + dExp) / 2 - dExp - η) * M.L2 * (Fintype.card M.Φ * Real.log 2) := by rw [hL]; ring
  have eSE : @FlagConfig.SE _ _ _ M.C M.thr M.hτ =
      @FlagConfig.SE _ _ _ M.C (Real.exp (-((1 + dExp) / 2 * Real.log M.C.m))) M.hτ := rfl
  have eSEP : @FlagConfig.SEP _ _ _ M.C M.thr M.hτ _ M.pt =
      @FlagConfig.SEP _ _ _ M.C (Real.exp (-((1 + dExp) / 2 * Real.log M.C.m))) M.hτ _ M.pt := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [M.E_J, le_div_iff₀ hpos, eSE]; unfold Θ; linarith
  · rw [M.E_J, div_le_iff₀ hpos, eSE]; unfold Θ; linarith
  · rw [M.E_infoP, le_div_iff₀ hpos, eSEP]; linarith

/-- Lemma 4.4 for the model (`Segments.FlagTree.good_positions`). -/
theorem good_count {lam0 α1 κ ε16 c4_3 η : ℝ} {r : ℕ} (hlam0 : 0 < lam0) (hlam0' : lam0 < 1)
    (hα1 : 0 < α1) (hα1' : α1 ≤ 1 / 2) (hκr : 1 ≤ κ * 2 ^ r)
    (h16 : M.T.E (fun f => ∑ i ∈ range (M.stop f),
      if M.T.sb i f < lam0 then M.T.J i f else 0) ≤ ε16)
    (h17 : c4_3 ≤ M.T.E (fun f => ∑ i ∈ range (M.stop f), M.T.infoP M.pt i f))
    (h18 : M.T.E (fun f => ∑ i ∈ range (M.stop f),
      if M.T.Near (xn M.C) κ i f then M.T.infoP M.pt i f else 0) ≤ η) :
    c4_3 - ε16 - binEntropy α1 / Real.log 2 * (M.Θ / (-Real.logb 2 (1 - lam0)) + 1)
        - 2 / (α1 * (-Real.logb 2 (1 - α1))) * η ≤
      M.T.E (fun f => ∑ i ∈ range (M.stop f),
        if M.good lam0 (α1 / 2 ^ (r + 1)) κ r i f then 1 else 0) :=
  M.T.good_positions M.pt (xn M.C) (fun i f => M.key_floor i f) M.stop M.isStop M.Θ M.Θ_nonneg
    (fun f i h => M.hthr f i h) lam0 α1 κ ε16 c4_3 η r hlam0 hlam0' hα1 hα1' hκr h16 h17 h18

/-- §4.3 for the model (`Segments.FlagTree.segments_main` and `exists_offset`). -/
theorem segments {lam0 lam α γ : ℝ} {r K Q B Mn : ℕ} {g1 e e' ε2 ζ G0 : ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hK : 0 < K) (hB : 1 ≤ B) (hQK : Q ≤ K) (hg1 : 0 ≤ g1)
    (he : 0 < e) (he' : 0 < e')
    (hM : ∀ f, (M.path lam0 lam α γ r f).nU ≤ Mn)
    (h2 : M.T.E (fun f => ∑ i ∈ range (M.stop f),
      if M.T.sb i f < lam then M.T.J i f else 0) ≤ ε2)
    (hz : M.T.E (fun f => ((M.path lam0 lam α γ r f).gapCount Mn Q K : ℝ)) ≤ ζ)
    (hG : G0 ≤ M.T.E (fun f => ∑ i ∈ range (M.stop f),
      if M.good lam0 α γ r i f then 1 else 0)) :
    ∃ o < K, (G0 - K - (g1 * K + 1) * ((Mn : ℝ) / K + 1) - ε2 / e - ζ / e'
        - 2 * (M.Θ / (-Real.logb 2 (1 - lam)) + 1) / (e * (B : ℝ) ^ 4)) / K ≤
      M.T.E (M.nsel lam0 lam α γ r K Q B g1 e e' o) := by
  have hmain := M.T.segments_main M.stop M.isStop M.Θ M.Θ_nonneg (fun f i h => M.hthr f i h)
    lam0 lam hlam hlam1 (M.good lam0 α γ r) (fun i f h => h.1) K Q B Mn g1 e e' ε2 ζ G0 hK hB hQK
    hg1 he he' hM h2 hz hG
  exact M.T.exists_offset M.stop lam0 lam (M.good lam0 α γ r) K Q B g1 e e' hK _ hmain

/-- Number of units along every path: at most `2 Θ / c_t + 2`, `c_t = min 1 (-log(1 - λ₀))`. -/
theorem nU_le (hm2 : 2 ≤ M.F.m) {lam0 lam α γ : ℝ} {r : ℕ} (hlam0 : 0 < lam0)
    (hlam0' : lam0 < 1) (f : M.Φ) :
    ((M.path lam0 lam α γ r f).nU : ℝ) ≤ 2 * M.Θ / min 1 (-Real.logb 2 (1 - lam0)) + 2 :=
  M.T.nU_le M.stop M.Θ (M.Θ_pos hm2) (fun f i h => M.hthr f i h) lam0 lam hlam0 hlam0'
    (M.good lam0 α γ r) f

/-- A complete segment of `K` units carries information at least `⌊K/2⌋ c_t`. -/
theorem seg_info_ge {lam0 lam α γ : ℝ} {r : ℕ} (f : M.Φ) (K j : ℕ) (hKj : K ≤ j)
    (hj : j ≤ (M.path lam0 lam α γ r f).nU) :
    ((K / 2 : ℕ) : ℝ) * min 1 (-Real.logb 2 (1 - lam0)) ≤
      ∑ i ∈ (range (M.stop f)).filter ((M.path lam0 lam α γ r f).InSeg K j), M.T.J i f :=
  M.T.seg_info_ge M.stop lam0 lam (M.good lam0 α γ r) f K j hKj hj

/-- The ordinary information of a segment of `K` units is at most `K C_λ`. -/
theorem seg_ord_info_le {lam0 lam α γ : ℝ} {r : ℕ} (hlam : 0 < lam) (hlam' : lam < 1)
    (f : M.Φ) (K j : ℕ) (hKj : K ≤ j) (hj : j ≤ (M.path lam0 lam α γ r f).nU) :
    ∑ i ∈ (range (M.stop f)).filter ((M.path lam0 lam α γ r f).InSeg K j),
        (if lam ≤ M.T.sb i f then M.T.J i f else 0) ≤
      K * ((1 / (-Real.logb 2 (1 - lam)) + 1) * (-Real.logb 2 lam)) :=
  M.T.seg_ord_info_le M.stop lam0 lam hlam hlam' (M.good lam0 α γ r) f K j hKj hj

/-- At a good position the actual angle information given `P` is at least `c_* = -log(1-α)`. -/
theorem infoP_ge_of_good {lam0 α γ : ℝ} {r i : ℕ} {f : M.Φ} (h : M.good lam0 α γ r i f) :
    -Real.logb 2 (1 - α) ≤ M.T.infoP M.pt i f :=
  M.T.infoP_ge_of_good M.pt h

end TreeModel

/-- `(n + 1)/2^n` is eventually small. -/
theorem exists_nat_div_two_pow_le {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ((n : ℝ) + 1) / 2 ^ n ≤ ε := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)
  have h2 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 := h1.add h2
  rw [zero_add] at h3
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 h3 ε hε
  refine ⟨N0, ?_⟩
  have h := hN0 N0 le_rfl
  rw [Real.dist_eq, sub_zero] at h
  have e : ((N0 : ℝ) + 1) / 2 ^ N0 = (N0 : ℝ) ^ 1 / 2 ^ N0 + (1 / 2) ^ N0 := by
    rw [pow_one, one_div_pow, add_div, one_div]
  rw [e]
  exact (le_abs_self _).trans h.le

/-- The binary entropy is small near `0`. -/
theorem exists_binEntropy_small {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ binEntropy a ≤ ε := by
  have hc := Real.binEntropy_continuous.tendsto 0
  rw [Real.binEntropy_zero] at hc
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.1 hc ε hε
  have hpos : 0 < min (δ / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
  refine ⟨min (δ / 2) (1 / 2), hpos, min_le_right _ _, ?_⟩
  have h1 : dist (min (δ / 2) (1 / 2)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have := hball h1
  rw [Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans this.le


set_option maxHeartbeats 1000000 in
/-- **The tree models.**  Assuming `dExp < 1` (the case to be refuted), with the explicit hypothesis
`GeomHyp` (inputs of `Forks.lemma4_2_geom`): fixed `λ₀, α, γ, r₀`
(good positions `GoodAt pt λ₀ α γ r₀`, so `c_* = -log(1 - α)`, see
`TreeModel.infoP_ge_of_good`), `g₀, g₁`, and a family of models `M m` (setups of `m` windows
for `m ≥ m₁`, with a chosen slope-grid shift) satisfying `b = m^{-d+o(1)}`, (5.2), Corollary 4.3, (4.3), and a
subsequence `φ` such that: for every `e > 0` there is `λ < λ₀`, for every `e' > 0` some `Q`, for
every large `B` and then every large `K`, along `φ` for large `m` some offset `o < K` has expected
number of selected complete segments at least `g₀ 𝒩`, `𝒩 = log₂ m / K`. -/
theorem treeModels_exist (hd : dExp < 1) {CA : ℝ → ℝ} {CI CL : ℝ → ℕ → ℝ} (hCL : ∀ ξ b1, 0 ≤ CL ξ b1)
    (hG : GeomHyp (1 / dExp) CA CI CL) :
    ∃ (lam0 α γ g0 g1 : ℝ) (r0 : ℕ),
      0 < lam0 ∧ lam0 < 1 ∧ 0 < α ∧ 0 < γ ∧ 0 < g0 ∧ 0 < g1 ∧
      ∃ (M : ℕ → TreeModel) (m1 : ℕ),
        (∀ m, m1 ≤ m → (M m).F.m = m ∧ m ^ 10 ≤ (M m).N ∧ (M m).N ≤ 2 * m ^ 10) ∧
        (∀ m, 2 ≤ (M m).F.m ∧ (M m).N ≤ 2 * (M m).F.m ^ 10) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
          ((M m).F.m : ℝ) ^ (-(dExp + ε)) ≤ (M m).F.b ∧
            (M m).F.b ≤ ((M m).F.m : ℝ) ^ (-(dExp - ε))) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ (I : Set ℝ), I.OrdConnected →
          ∀ (U : Finset (Fin (M m).N)) (E : Finset (ℕ × Fin (M m).N)),
          (∀ f ∈ E, f ∈ (M m).F.flags → (M m).F.flagSlope f ∈ I ∧ f.2 ∈ U) →
          0 < (M m).F.prob E →
          -Real.logb 2 ((M m).F.r I U) ≤ dExp * (-Real.logb 2 ((M m).F.prob E)) +
            (1 - dExp) * max (-Real.logb 2 ((M m).F.prob E) - (M m).L2) 0 + ε * (M m).L2) ∧
        (∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
          (M m).Θ ≤ (M m).T.E (fun f => ∑ i ∈ range ((M m).stop f), (M m).T.J i f) ∧
          (M m).T.E (fun f => ∑ i ∈ range ((M m).stop f), (M m).T.J i f) ≤
            (M m).Θ + η * (M m).L2 ∧
          ((1 + dExp) / 2 - dExp - η) * (M m).L2 ≤
            (M m).T.E (fun f => ∑ i ∈ range ((M m).stop f), (M m).T.infoP (M m).pt i f)) ∧
        (∀ η : ℝ, 0 < η → ∃ l : ℝ, 0 < l ∧ ∀ᶠ m : ℕ in atTop,
          (M m).T.E (fun f => ∑ i ∈ range ((M m).stop f),
            if (M m).T.sb i f < l then (M m).T.J i f else 0) ≤ η * (M m).L2) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ e : ℝ, 0 < e → ∃ lam : ℝ, 0 < lam ∧ lam < lam0 ∧
            ∀ e' : ℝ, 0 < e' → ∃ Q : ℕ, ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K →
              ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∃ o < K,
                g0 * ((M (φ m)).L2 / K) ≤
                  (M (φ m)).T.E ((M (φ m)).nsel lam0 lam α γ r0 K Q B g1 e e' o) := by
  -- exponents
  have hdh := half_le_dExp
  have hd0 : 0 < dExp := by linarith
  have hp : 1 < 1 / dExp := by rw [lt_div_iff₀ hd0]; linarith
  obtain ⟨β, hβ⟩ : ∃ x : ℝ, x = (1 - dExp) / 2 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; linarith
  obtain ⟨a0, ha0⟩ : ∃ x : ℝ, x = (1 + dExp) / 2 := ⟨_, rfl⟩
  have ha00 : 0 < a0 := by rw [ha0]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the family of flag setups
  obtain ⟨Nf, F, hFev, hFb, hF11⟩ := Flags.lemma2_4_lemma5_1_eq5_2 hp prop_eq2_1_dExp
    (fun ε hε => by rw [one_div_one_div]; exact hlow_dExp ε hε)
    (fun ε hε => by rw [one_div_one_div]; exact hup_dExp ε hε)
  obtain ⟨m1, hm1⟩ := eventually_atTop.1 (hFev.and (eventually_ge_atTop 2))
  have hP := fun m => hm1 (max m m1) (le_max_right m m1)
  have hmpos : ∀ m, 0 < (F (max m m1)).m := fun m => by
    rw [(hP m).1.1]; have := (hP m).2; omega
  -- Lemma 4.2 at the level of λ₀, and Corollary 4.3
  obtain ⟨l1, hl1, δ1, hδ1, L01, h6a⟩ := lemma4_2_geom (1 / dExp) hp CA CI CL hCL
    (show (0 : ℝ) < β / 8 by positivity)
  simp only [one_div_one_div] at h6a
  obtain ⟨δ2, hδ2, L02, h17a⟩ := cor4_3_geom (1 / dExp) hp CA CI CL hCL
    (show (0 : ℝ) < β / 8 by positivity)
  simp only [one_div_one_div] at h17a
  -- λ₀, α₁, κ, r
  obtain ⟨lam0, hlam0⟩ : ∃ x : ℝ, x = min l1 (1 / 2) := ⟨_, rfl⟩
  have hlam00 : 0 < lam0 := by rw [hlam0]; exact lt_min hl1 (by norm_num)
  have hlam01 : lam0 < 1 := by rw [hlam0]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlam0l1 : lam0 ≤ l1 := by rw [hlam0]; exact min_le_left _ _
  obtain ⟨c0, hc0⟩ : ∃ x : ℝ, x = -Real.logb 2 (1 - lam0) := ⟨_, rfl⟩
  have hc00 : 0 < c0 := by rw [hc0]; exact neg_logb_one_sub_pos hlam00 hlam01
  obtain ⟨α1, hα10, hα11, hα1h⟩ :=
    exists_binEntropy_small (show 0 < β / 8 * (c0 / a0) * Real.log 2 by positivity)
  obtain ⟨c1, hc1⟩ : ∃ x : ℝ, x = -Real.logb 2 (1 - α1) := ⟨_, rfl⟩
  have hc10 : 0 < c1 := by rw [hc1]; exact neg_logb_one_sub_pos hα10 (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_div_two_pow_le (show 0 < β * α1 * c1 / 576 by positivity)
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = 1 / 2 ^ n := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hκr : 1 ≤ κ * 2 ^ n := by
    rw [hκ, one_div, inv_mul_cancel₀ (by positivity)]
  have hκlog : κ * (1 + Real.logb 2 (1 / κ)) = ((n : ℝ) + 1) / 2 ^ n := by
    rw [hκ, one_div_one_div, ← Real.rpow_natCast, Real.logb_rpow two_pos (by norm_num)]
    ring
  obtain ⟨α, hα⟩ : ∃ x : ℝ, x = α1 / 2 ^ (n + 1) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  -- the models: setups with a good shift of the slope grid
  have hgen := fun m => (hP m).1.2.2.2.1
  have hxm := fun m => (hP m).1.2.2.2.2.1
  have hσm := fun m => (hP m).1.2.2.2.2.2
  have hsh := fun m => exists_good_shift (F (max m m1)) (hmpos m) eq2_6DiscHyp_holds (hσm m) hκ0 hκ1
  choose θs hθs hθb using hsh
  let M : ℕ → TreeModel := fun m =>
    ⟨Nf (max m m1), F (max m m1), hmpos m, θs m, hθs m, hgen m, hxm m, hσm m⟩
  have hMm : ∀ m, (M m).F.m = max m m1 := fun m => (hP m).1.1
  have hMN : ∀ m, (M m).N ≤ 2 * (M m).F.m ^ 10 := fun m => by
    rw [hMm m]; exact (hP m).1.2.2.1
  have hM2 : ∀ m, 2 ≤ (M m).F.m := fun m => by rw [hMm m]; exact (hP m).2
  have hgeo : ∀ m, ∃ G : ActData (M m).C (1 / dExp) CA (M m).F.b,
      (M m).C.Lemma4_1Win G.act (M m).F.b CL ∧ FlagConfig.Lemma4_1Int G.act CI :=
    fun m => hG _ (M m).F (M m).hm (M m).θ (M m).hθ (M m).gen (M m).hx (M m).hσ
  have h18M : ∀ m, (M m).T.E (fun f => ∑ i ∈ range ((M m).stop f),
      if (M m).T.Near (xn (M m).C) κ i f then (M m).T.infoP (M m).pt i f else 0) ≤
      2 + 36 * κ * (1 + Real.logb 2 (1 / κ)) * (M m).L2 :=
    fun m => hθb m (M m).hτ
  -- eventual facts
  have hbev : ∀ δ > 0, ∀ᶠ m in atTop,
      Real.log (1 / (M m).F.b) ≤ (dExp + δ) * Real.log (M m).C.m := by
    intro δ hδ
    obtain ⟨K0, hK0⟩ := eventually_atTop.1 (hFb δ hδ)
    refine eventually_atTop.2 ⟨K0, fun m hm => ?_⟩
    have h := (hK0 (max m m1) (le_trans hm (le_max_left _ _))).1
    rw [one_div_one_div] at h
    apply (M m).log_inv_b_le
    rw [hMm m]; exact h
  have hlogev : ∀ L0 : ℝ, ∀ᶠ m in atTop, L0 ≤ Real.log (M m).C.m := by
    intro L0
    have ht : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨K0, hK0⟩ := eventually_atTop.1 (ht.eventually_ge_atTop L0)
    refine eventually_atTop.2 ⟨max K0 1, fun m hm => ?_⟩
    have h1 := hK0 m (le_trans (le_max_left _ _) hm)
    show L0 ≤ Real.log (M m).F.m
    rw [hMm m]
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_right _ _) hm
    have : Real.log m ≤ Real.log ((max m m1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast le_max_left m m1)
    linarith
  have hL2ev : ∀ c : ℝ, ∀ᶠ m in atTop, c ≤ (M m).L2 := by
    intro c
    filter_upwards [hlogev (c * Real.log 2)] with m hm
    rw [(M m).log_m_eq] at hm
    exact le_of_mul_le_mul_right hm hlog2
  have h16ev : ∀ᶠ m in atTop, (M m).T.E (fun f => ∑ i ∈ range ((M m).stop f),
      if (M m).T.sb i f < lam0 then (M m).T.J i f else 0) ≤ β / 8 * (M m).L2 := by
    filter_upwards [hbev δ1 hδ1, hlogev L01] with m hb hL
    exact (M m).rare_bound h6a (hgeo m) hlam0l1 hb ((M m).log_card_le (hMN m) (hM2 m)) hL
  have h17ev : ∀ᶠ m in atTop, ((1 + dExp) / 2 - dExp - β / 8) * (M m).L2 ≤
      (M m).T.E (fun f => ∑ i ∈ range ((M m).stop f), (M m).T.infoP (M m).pt i f) := by
    filter_upwards [hbev δ2 hδ2, hlogev L02] with m hb hL
    exact ((M m).cor4_3_bound h17a (hgeo m) hb ((M m).log_card_le (hMN m) (hM2 m)) hL).2.2
  -- units, the counts `n_t` of the look-ahead requirement (Proposition 4.5), and the subsequence
  obtain ⟨ct, hct⟩ : ∃ x : ℝ, x = min 1 c0 := ⟨_, rfl⟩
  have hct0 : 0 < ct := by rw [hct]; exact lt_min one_pos hc00
  obtain ⟨g1, hg1⟩ : ∃ x : ℝ, x = β * ct / (64 * a0) := ⟨_, rfl⟩
  have hg10 : 0 < g1 := by rw [hg1]; positivity
  let Mn : ℕ → ℕ := fun m => ⌊2 * (M m).Θ / ct + 2⌋₊
  have hMn2 : ∀ m, 2 ≤ Mn m := fun m => by
    apply Nat.le_floor
    have : 0 ≤ 2 * (M m).Θ / ct := div_nonneg (by have := (M m).Θ_nonneg; linarith) hct0.le
    push_cast; linarith
  have hMnR : ∀ m, (Mn m : ℝ) ≤ 2 * (M m).Θ / ct + 2 := fun m =>
    Nat.floor_le (by have := (M m).Θ_nonneg; positivity)
  -- `nf m t = E n_t / Mn`: the expected frequency of the units whose next good unit is exactly `t`
  -- places ahead; every unit is counted at most once, so `∑_t nf m t ≤ 1`
  let nf : ℕ → ℕ → ℝ := fun m t => (M m).T.E (fun f =>
    (((M m).path lam0 lam0 α κ n f).nextCount (Mn m) t : ℝ)) / Mn m
  have hMnpos : ∀ m, (0 : ℝ) < Mn m := fun m => by
    have := hMn2 m; exact_mod_cast (show 0 < Mn m by omega)
  have hnf0 : ∀ m t, 0 ≤ nf m t := fun m t =>
    div_nonneg ((M m).T.E_nonneg fun f => Nat.cast_nonneg _) (hMnpos m).le
  have hnfsum : ∀ m T, ∑ t ∈ range T, nf m t ≤ 1 := fun m T => by
    have hE : ∑ t ∈ range T, (M m).T.E (fun f =>
        (((M m).path lam0 lam0 α κ n f).nextCount (Mn m) t : ℝ)) =
        (M m).T.E (fun f => ∑ t ∈ range T,
          (((M m).path lam0 lam0 α κ n f).nextCount (Mn m) t : ℝ)) := ((M m).T.E_sum _ _).symm
    show ∑ t ∈ range T, (M m).T.E _ / Mn m ≤ 1
    rw [← Finset.sum_div, div_le_one (hMnpos m), hE]
    calc _ ≤ (M m).T.E (fun _ => (Mn m : ℝ)) :=
          (M m).T.E_mono fun f => PathData.sum_nextCount_le _ _ _
      _ = Mn m := (M m).T.E_const _
  obtain ⟨φ, hφ, hgap⟩ := exists_subseq_tail nf 1 hnf0 hnfsum
  refine ⟨lam0, α, κ, β / 8, g1, n, hlam00, hlam01, hα0, hκ0, by positivity, hg10, M, m1,
    ?_, fun m => ⟨hM2 m, hMN m⟩, ?_, ?_, ?_, ?_, φ, hφ, ?_⟩
  · -- the family
    intro m hm
    have hmax : max m m1 = m := max_eq_left hm
    refine ⟨by rw [hMm m, hmax], ?_, ?_⟩
    · calc m ^ 10 = (max m m1) ^ 10 := by rw [hmax]
        _ ≤ Nf (max m m1) := (hP m).1.2.1
    · calc (M m).N = Nf (max m m1) := rfl
        _ ≤ 2 * (max m m1) ^ 10 := (hP m).1.2.2.1
        _ = 2 * m ^ 10 := by rw [hmax]
  · -- Lemma 2.4: b = m^{-d+o(1)}
    intro ε hε
    obtain ⟨K0, hK0⟩ := eventually_atTop.1 (hFb ε hε)
    refine eventually_atTop.2 ⟨K0, fun m hm => ?_⟩
    have h := hK0 (max m m1) (le_trans hm (le_max_left _ _))
    rw [one_div_one_div] at h
    rw [hMm m]; exact h
  · -- (5.2)
    intro ε hε
    obtain ⟨K0, hK0⟩ := eventually_atTop.1 (hF11 ε hε)
    refine eventually_atTop.2 ⟨K0, fun m hm => ?_⟩
    have h := hK0 (max m m1) (le_trans hm (le_max_left _ _))
    rw [one_div_one_div] at h
    intro I hI U E hE hpos
    have := h I hI U E hE hpos
    unfold TreeModel.L2
    rw [hMm m]
    exact this
  · -- Corollary 4.3
    intro η hη
    obtain ⟨δ, hδ, L0, h17⟩ := cor4_3_geom (1 / dExp) hp CA CI CL hCL hη
    simp only [one_div_one_div] at h17
    filter_upwards [hbev δ hδ, hlogev L0] with m hb hL
    exact (M m).cor4_3_bound h17 (hgeo m) hb ((M m).log_card_le (hMN m) (hM2 m)) hL
  · -- (4.3)
    intro η hη
    obtain ⟨l, hl, δ, hδ, L0, h6⟩ := lemma4_2_geom (1 / dExp) hp CA CI CL hCL hη
    simp only [one_div_one_div] at h6
    refine ⟨l, hl, ?_⟩
    filter_upwards [hbev δ hδ, hlogev L0] with m hb hL
    exact (M m).rare_bound h6 (hgeo m) le_rfl hb ((M m).log_card_le (hMN m) (hM2 m)) hL
  · -- the selected segments
    intro e he
    obtain ⟨le, hle, δe, hδe, L0e, h6e⟩ := lemma4_2_geom (1 / dExp) hp CA CI CL hCL
      (show (0 : ℝ) < e * β / 16 by positivity)
    simp only [one_div_one_div] at h6e
    obtain ⟨lam, hlam⟩ : ∃ x : ℝ, x = min le (lam0 / 2) := ⟨_, rfl⟩
    have hlam0' : 0 < lam := by rw [hlam]; exact lt_min hle (by positivity)
    have hlamle : lam ≤ le := by rw [hlam]; exact min_le_left _ _
    have hlamlt : lam < lam0 := by
      rw [hlam]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨lam, hlam0', hlamlt, ?_⟩
    intro e' he'
    obtain ⟨cl, hcl⟩ : ∃ x : ℝ, x = -Real.logb 2 (1 - lam) := ⟨_, rfl⟩
    have hcl0 : 0 < cl := by rw [hcl]; exact neg_logb_one_sub_pos hlam0' (by linarith)
    obtain ⟨δz, hδz⟩ : ∃ x : ℝ, x = e' * β * ct / (32 * a0) := ⟨_, rfl⟩
    have hδz0 : 0 < δz := by rw [hδz]; positivity
    obtain ⟨Q, hQ⟩ := hgap δz hδz0
    refine ⟨Q, ⌈32 * a0 / (cl * e * β)⌉₊ + 1, fun B hB =>
      ⟨max Q (⌈32 * a0 / (ct * β)⌉₊ + 1), fun K hK => ?_⟩⟩
    have hQK : Q ≤ K := le_trans (le_max_left _ _) hK
    obtain ⟨m0z, hm0z⟩ := hQ K
    have hK1 : 1 ≤ K := le_trans (Nat.le_add_left 1 _) (le_trans (le_max_right _ _) hK)
    have hKpos : 0 < K := hK1
    have hKR0 : (0 : ℝ) < K := by exact_mod_cast hKpos
    have hKR : 32 * a0 / (ct * β) ≤ (K : ℝ) := by
      have h1 : ((⌈32 * a0 / (ct * β)⌉₊ + 1 : ℕ) : ℝ) ≤ K := by
        exact_mod_cast le_trans (le_max_right _ _) hK
      have h2 := Nat.le_ceil (32 * a0 / (ct * β))
      push_cast at h1
      linarith
    have hB1 : 1 ≤ B := le_trans (Nat.le_add_left 1 _) hB
    have hBR : 32 * a0 / (cl * e * β) ≤ (B : ℝ) := by
      have h1 : ((⌈32 * a0 / (cl * e * β)⌉₊ + 1 : ℕ) : ℝ) ≤ B := by exact_mod_cast hB
      have h2 := Nat.le_ceil (32 * a0 / (cl * e * β))
      push_cast at h1
      linarith
    obtain ⟨C2, hC2⟩ : ∃ x : ℝ, x = K + 2 * g1 + g1 * K + 4 + β * ct / (16 * a0) + 2 / e +
      4 / (α1 * c1) := ⟨_, rfl⟩
    have h2ev : ∀ᶠ m in atTop, (M m).T.E (fun f => ∑ i ∈ range ((M m).stop f),
        if (M m).T.sb i f < lam then (M m).T.J i f else 0) ≤ e * β / 16 * (M m).L2 := by
      filter_upwards [hbev δe hδe, hlogev L0e] with m hb hL
      exact (M m).rare_bound h6e (hgeo m) hlamle hb ((M m).log_card_le (hMN m) (hM2 m)) hL
    have hφt := hφ.tendsto_atTop
    have hev := (hφt.eventually h16ev).and ((hφt.eventually h17ev).and
      ((hφt.eventually h2ev).and (hφt.eventually (hL2ev (32 * C2 / (3 * β))))))
    obtain ⟨m0, hm0⟩ := eventually_atTop.1 hev
    refine ⟨max m0 m0z, fun m hm => ?_⟩
    obtain ⟨h16m, h17m, h2m, hLm⟩ := hm0 m (le_trans (le_max_left _ _) hm)
    have hzm := hm0z m (le_trans (le_max_right _ _) hm)
    -- the model along the subsequence
    set M' := M (φ m) with hM'
    set L := M'.L2 with hL
    have hL0 : 0 ≤ L := M'.L2_nonneg
    have hΘ : M'.Θ = a0 * L := by rw [ha0]; rfl
    -- units
    have hMn : ∀ f, (M'.path lam0 lam α κ n f).nU ≤ Mn (φ m) := by
      intro f
      apply Nat.le_floor
      have := M'.nU_le (hM2 (φ m)) (lam := lam) (α := α) (γ := κ) (r := n) hlam00 hlam01 f
      rw [← hc0, ← hct] at this
      exact this
    -- the look-ahead requirement
    have hgapE : M'.T.E (fun f => ((M'.path lam0 lam α κ n f).gapCount (Mn (φ m)) Q K : ℝ)) ≤
        δz * Mn (φ m) := by
      -- the gap count is `∑_{Q<t≤K} n_t`
      have e1 : ∀ f, ((M'.path lam0 lam α κ n f).gapCount (Mn (φ m)) Q K : ℝ) =
          ∑ t ∈ Ioc Q K, (((M'.path lam0 lam0 α κ n f).nextCount (Mn (φ m)) t : ℝ)) :=
        fun f => (M'.path lam0 lam0 α κ n f).gapCount_eq_sum _ Q K
      simp_rw [e1]
      have hE : M'.T.E (fun f => ∑ t ∈ Ioc Q K,
          (((M'.path lam0 lam0 α κ n f).nextCount (Mn (φ m)) t : ℝ))) =
          ∑ t ∈ Ioc Q K, M'.T.E (fun f =>
            ((M'.path lam0 lam0 α κ n f).nextCount (Mn (φ m)) t : ℝ)) := M'.T.E_sum _ _
      have ht : ∀ t, M'.T.E (fun f =>
          ((M'.path lam0 lam0 α κ n f).nextCount (Mn (φ m)) t : ℝ)) = nf (φ m) t * Mn (φ m) :=
        fun t => by
          show _ = M'.T.E _ / Mn (φ m) * Mn (φ m)
          rw [div_mul_cancel₀ _ (hMnpos (φ m)).ne']
      rw [hE, Finset.sum_congr rfl fun t _ => ht t, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hzm (hMnpos (φ m)).le
    -- good positions
    have hG0 := M'.good_count (r := n) (κ := κ) hlam00 hlam01 hα10 hα11 hκr h16m h17m (h18M (φ m))
    rw [← hα] at hG0
    -- selected segments
    obtain ⟨o, ho, hsel⟩ := M'.segments (lam0 := lam0) (α := α) (γ := κ) (r := n) (B := B)
      hlam0' (by linarith) hKpos hB1 hQK hg10.le he he' hMn h2m hgapE hG0
    refine ⟨o, ho, ?_⟩
    refine le_trans ?_ hsel
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hKR0]
    -- the arithmetic
    rw [← hc0, ← hc1, ← hcl] at *
    have hMnR' : (Mn (φ m) : ℝ) ≤ 2 * a0 * L / ct + 2 := by
      have := hMnR (φ m); rw [hΘ] at this; linarith [show 2 * (a0 * L) / ct = 2 * a0 * L / ct by ring]
    have hMn0 : (0 : ℝ) ≤ Mn (φ m) := Nat.cast_nonneg _
    -- binary entropy term
    set hh := binEntropy α1 / Real.log 2 with hhh
    have hh0 : 0 ≤ hh := div_nonneg (Real.binEntropy_nonneg hα10.le (by linarith)) hlog2.le
    have hh1 : hh ≤ 1 := by
      rw [hhh, div_le_one hlog2]; exact Real.binEntropy_le_log_two
    have hhc : hh * (a0 / c0) ≤ β / 8 := by
      have h1 : hh ≤ β / 8 * (c0 / a0) := by
        rw [hhh, div_le_iff₀ hlog2]; exact hα1h
      calc hh * (a0 / c0) ≤ β / 8 * (c0 / a0) * (a0 / c0) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = β / 8 := by field_simp
    have hT0 : hh * (M'.Θ / c0 + 1) ≤ β / 8 * L + 1 := by
      rw [hΘ]
      have : hh * (a0 * L / c0) = hh * (a0 / c0) * L := by ring
      have h2 : hh * (a0 / c0) * L ≤ β / 8 * L := mul_le_mul_of_nonneg_right hhc hL0
      have h3 : hh * (a0 * L / c0 + 1) = hh * (a0 * L / c0) + hh := by ring
      linarith only [this, h2, hh1, h3]
    have hT18 : 2 / (α1 * c1) * (2 + 36 * κ * (1 + Real.logb 2 (1 / κ)) * L) ≤
        4 / (α1 * c1) + β / 8 * L := by
      have e1 : 36 * κ * (1 + Real.logb 2 (1 / κ)) * L = 36 * (κ * (1 + Real.logb 2 (1 / κ))) * L := by ring
      rw [e1, hκlog]
      have h1 : 2 / (α1 * c1) * (36 * (((n : ℝ) + 1) / 2 ^ n) * L) ≤
          2 / (α1 * c1) * (36 * (β * α1 * c1 / 576) * L) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hL0
        linarith
      have h2 : 2 / (α1 * c1) * (36 * (β * α1 * c1 / 576) * L) = β / 8 * L := by
        field_simp; ring
      have h3 : 2 / (α1 * c1) * (2 + 36 * (((n : ℝ) + 1) / 2 ^ n) * L) =
          4 / (α1 * c1) + 2 / (α1 * c1) * (36 * (((n : ℝ) + 1) / 2 ^ n) * L) := by ring
      linarith
    have hT1 : g1 * Mn (φ m) ≤ β / 32 * L + 2 * g1 := by
      have h1 : g1 * Mn (φ m) ≤ g1 * (2 * a0 * L / ct + 2) := mul_le_mul_of_nonneg_left hMnR' hg10.le
      have h2 : g1 * (2 * a0 * L / ct + 2) = β / 32 * L + 2 * g1 := by
        rw [hg1]; field_simp; ring
      linarith
    have hT2 : (Mn (φ m) : ℝ) / K ≤ β / 16 * L + 2 := by
      have h1 : (Mn (φ m) : ℝ) / K ≤ (2 * a0 * L / ct + 2) / K := div_le_div_of_nonneg_right hMnR' hKR0.le
      have h2 : (2 * a0 * L / ct + 2) / K = (2 * a0 / (ct * K)) * L + 2 / K := by
        field_simp
      have h3 : 2 * a0 / (ct * K) ≤ β / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hKR (show (0 : ℝ) ≤ ct * β by positivity)
        have e : ct * β * (32 * a0 / (ct * β)) = 32 * a0 := by field_simp
        linarith only [this, e]
      have h4 : 2 / (K : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hKR0]; have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
        linarith
      have h5 : (2 * a0 / (ct * K)) * L ≤ β / 16 * L := mul_le_mul_of_nonneg_right h3 hL0
      linarith
    have hT3 : e * β / 16 * L / e = β / 16 * L := by field_simp
    have hT4 : δz * Mn (φ m) / e' ≤ β / 16 * L + β * ct / (16 * a0) := by
      have h1 : δz * Mn (φ m) / e' ≤ δz * (2 * a0 * L / ct + 2) / e' :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMnR' hδz0.le) he'.le
      have h2 : δz * (2 * a0 * L / ct + 2) / e' = β / 16 * L + β * ct / (16 * a0) := by
        rw [hδz]; field_simp; ring
      linarith
    have hT5 : 2 * (M'.Θ / cl + 1) / (e * (B : ℝ) ^ 4) ≤ β / 16 * L + 2 / e := by
      have hBR1 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
      have hB4 : (B : ℝ) ≤ (B : ℝ) ^ 4 := by
        calc (B : ℝ) = (B : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (B : ℝ) ^ 4 := pow_le_pow_right₀ hBR1 (by norm_num)
      have hB4' : 32 * a0 / (cl * e * β) ≤ (B : ℝ) ^ 4 := hBR.trans hB4
      have hB40 : (0 : ℝ) < (B : ℝ) ^ 4 := by positivity
      rw [hΘ]
      have e1 : 2 * (a0 * L / cl + 1) / (e * (B : ℝ) ^ 4) =
          (2 * a0 / (cl * e * (B : ℝ) ^ 4)) * L + 2 / e * (1 / (B : ℝ) ^ 4) := by
        field_simp
      have h3 : 2 * a0 / (cl * e * (B : ℝ) ^ 4) ≤ β / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hB4' (show (0 : ℝ) ≤ cl * e * β by positivity)
        have e : cl * e * β * (32 * a0 / (cl * e * β)) = 32 * a0 := by field_simp
        linarith only [this, e]
      have h4 : 2 / e * (1 / (B : ℝ) ^ 4) ≤ 2 / e := by
        have : 1 / (B : ℝ) ^ 4 ≤ 1 := by
          rw [div_le_one hB40]; exact one_le_pow₀ hBR1
        have h2e : 0 ≤ 2 / e := by positivity
        exact mul_le_of_le_one_right h2e this
      have h5 : (2 * a0 / (cl * e * (B : ℝ) ^ 4)) * L ≤ β / 16 * L :=
        mul_le_mul_of_nonneg_right h3 hL0
      linarith
    have hexp : (g1 * K + 1) * ((Mn (φ m) : ℝ) / K + 1) =
        g1 * Mn (φ m) + g1 * K + (Mn (φ m) : ℝ) / K + 1 := by
      field_simp <;> ring
    have hβd : (1 + dExp) / 2 - dExp - β / 8 = 7 * β / 8 := by rw [hβ]; ring
    have hC2L : C2 ≤ 3 * β / 32 * L := by
      have h1 := hLm
      rw [div_le_iff₀ (by positivity)] at h1
      linarith only [h1]
    rw [hexp, hβd]
    linarith only [hT0, hT18, hT1, hT2, hT3, hT4, hT5, hC2L, hC2]

end Halving.SlopeTree
