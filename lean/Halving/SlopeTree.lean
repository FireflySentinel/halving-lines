module

public import Halving.Flags.Critical
public import Halving.BoundaryDiscrete
public import Halving.SlopeTree.Config
public import Halving.Forks

/-!
# The tree models: flags, slope tree, good positions and segments (§2.1, §4)

The objects are concrete, built from the flag setups
(`Flags.lemma2_4_lemma5_1_eq5_2`, with the hypotheses from §2 supplied by `Halving/Flags/Critical`):

* `TreeModel`: one setup `F : Flags.FlagSetup N` with a shift `θ` of the slope grid.  Its flags
  `Φ = Fl F` (equal weights), the point `pt` of a flag, the configuration `C` (`Forks.FlagConfig`), the
  flag tree `T` (`Segments.FlagTree`, keys `cidx θ i S`), the stopping level `stop` (the terminal cell `E`: first
  cell of mass `≤ m^{-a₀}`, `a₀ = (1 + d)/2`), `L2 = log₂ m`, `Θ = a₀ L2`.
* `TreeModel.good`, `TreeModel.path`, `TreeModel.nsel`: good positions (`Segments.FlagTree.GoodAt`), the path
  data (`Segments.FlagTree.pathOf`: major positions `sb ≥ λ₀`), and the number of selected segments
  (Proposition 4.5, `Segments.PathData.Sel` with `ν = c_* g/8`) that are complete segments for the
  offset `o` (cuts before the major positions `i_h, i_{h+K}, …`, `h = o + 2`).
* `treeModels_exist`: the conclusion, in the order of the parameters of §4.3.

Explicit hypothesis: `GeomHyp` (the inputs `ActData`, `Lemma4_1Win`, `Lemma4_1Int` of `Forks.lemma4_2_geom`,
`cor4_3_geom` for the configuration of a setup).  (2.6) for discrete shifts is `eq2_6_untrunc_disc` of
`Halving/BoundaryDiscrete` (`eq2_6DiscHyp_holds`).
-/

@[expose] public section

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
noncomputable def path (lam0 α γ : ℝ) (r : ℕ) (f : M.Φ) : PathData :=
  M.T.pathOf M.stop lam0 (M.good lam0 α γ r) f

/-- Number of selected segments (Proposition 4.5, `ν = c_* g/8`) along the path of `f` that are
complete segments for the offset `o`: the segment `[i_{s-K}, i_s)` with `(s - 2) mod K = o`. -/
noncomputable def nsel (lam0 α γ : ℝ) (r K B : ℕ) (g Λ : ℝ) (o : ℕ) (f : M.Φ) : ℝ :=
  ((M.path lam0 α γ r f).nsel K B g (nuOf α g) Λ o : ℝ)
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

/-- Proposition 4.5 for the model (`Segments.FlagTree.segments_main` and `exists_offset`). -/
theorem segments {lam0 α γ : ℝ} {r K B Q : ℕ} {g Λ ε1 H G0 : ℝ}
    (hlam0 : 0 < lam0) (hlam01 : lam0 < 1) (hK : 0 < K) (hB : 1 ≤ B) (hg : 0 ≤ g)
    (hν : 0 < nuOf α g) (hΛ : 0 < Λ) (hQB : (Q : ℝ) ≤ 2 * Real.logb 2 B)
    (hQν : (Q : ℝ) ≤ nuOf α g * K / 2) (hQΛ : (Q : ℝ) ≤ Λ)
    (hT : M.T.E (fun f => ∑ i ∈ range (M.stop f),
      if (M.path lam0 α γ r f).HasNext i ∧ (Q : ℝ) < (M.path lam0 α γ r f).Tn i ∧
        (M.path lam0 α γ r f).Tn i ≤ Λ * K then M.T.J i f else 0) ≤ ε1)
    (hH : M.T.E (fun f => ∑ i ∈ range (M.stop f), M.T.J i f) ≤ H)
    (hG : G0 ≤ M.T.E (fun f => ∑ i ∈ range (M.stop f),
      if M.good lam0 α γ r i f then 1 else 0)) :
    ∃ o < K, (G0 - (K + 1) - (g * K + 1) * ((M.Θ / (-Real.logb 2 (1 - lam0)) + 1) / K + 1)
        - H / Λ - 2 * (ε1 + 2 / (B : ℝ) ^ 2 * (M.Θ / (-Real.logb 2 (1 - lam0)) + 1)) / nuOf α g) / K ≤
      M.T.E (M.nsel lam0 α γ r K B g Λ o) := by
  have hmain := M.T.segments_main M.stop M.isStop M.Θ M.Θ_nonneg (fun f i h => M.hthr f i h)
    lam0 hlam0 hlam01 (M.good lam0 α γ r) (fun i f h => h.1) K B Q g (nuOf α g) Λ ε1 H G0 hK hB hg
    hν hΛ hQB hQν hQΛ hT hH hG
  exact M.T.exists_offset M.stop lam0 (M.good lam0 α γ r) K B g (nuOf α g) Λ hK _ hmain

/-- Number of major positions along every path: at most `Θ/c₀ + 1`, `c₀ = -log₂(1 - λ₀)`. -/
theorem nM_le {lam0 α γ : ℝ} {r : ℕ} (hlam0 : 0 < lam0) (hlam01 : lam0 < 1) (f : M.Φ) :
    ((M.path lam0 α γ r f).nM : ℝ) ≤ M.Θ / (-Real.logb 2 (1 - lam0)) + 1 :=
  M.T.nM_le M.stop M.Θ M.Θ_nonneg (fun f i h => M.hthr f i h) lam0 hlam0 hlam01
    (M.good lam0 α γ r) f

/-- The information along a path is at most `log₂ |Φ|`. -/
theorem sum_J_le_log (f : M.Φ) :
    ∑ i ∈ range (M.stop f), M.T.J i f ≤ Real.logb 2 (Fintype.card M.Φ) := by
  have h1 := M.T.sum_infoP FlagTree.triv (M.stop f) f
  rw [show M.T.cmP FlagTree.triv 0 f = 1 from M.T.cm_zero f, Real.logb_one, zero_sub] at h1
  show ∑ i ∈ range (M.stop f), M.T.infoP FlagTree.triv i f ≤ _
  rw [h1]
  have hpos := M.card_pos
  have hμ : M.T.μ f = 1 / (Fintype.card M.Φ : ℝ) := rfl
  have hle : 1 / (Fintype.card M.Φ : ℝ) ≤ M.T.cmP FlagTree.triv (M.stop f) f := by
    rw [← hμ]
    exact single_le_sum (f := M.T.μ) (fun g _ => (M.T.μ_pos g).le)
      (M.T.self_mem_cellP FlagTree.triv (M.stop f) f)
  have h2 := Real.logb_le_logb_of_le one_lt_two (by positivity) hle
  rw [one_div, Real.logb_inv] at h2
  linarith


/-- The expected information of the levels with `⌈T_i⌉ = t` (proof of Proposition 4.5). -/
noncomputable def infoAt (lam0 α γ : ℝ) (r t : ℕ) : ℝ :=
  M.T.E (fun f => ∑ i ∈ range (M.stop f),
    if (M.path lam0 α γ r f).HasNext i ∧ ⌈(M.path lam0 α γ r f).Tn i⌉₊ = t then M.T.J i f else 0)

theorem infoAt_nonneg {lam0 α γ : ℝ} {r : ℕ} (t : ℕ) : 0 ≤ M.infoAt lam0 α γ r t :=
  M.T.E_nonneg fun f => sum_nonneg fun i _ => by
    split_ifs
    · exact M.T.infoP_nonneg FlagTree.triv i f
    · exact le_rfl

/-- The levels with `⌈T_i⌉ ∈ s`. -/
theorem sum_infoAt_eq {lam0 α γ : ℝ} {r : ℕ} (s : Finset ℕ) :
    ∑ t ∈ s, M.infoAt lam0 α γ r t = M.T.E (fun f => ∑ i ∈ range (M.stop f),
      if (M.path lam0 α γ r f).HasNext i ∧ ⌈(M.path lam0 α γ r f).Tn i⌉₊ ∈ s
        then M.T.J i f else 0) := by
  unfold infoAt
  rw [← M.T.E_sum]
  congr 1
  funext f
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (M.path lam0 α γ r f).HasNext i
  · simp [h]
  · simp [h]

/-- `∑_t E[∑_{⌈T_i⌉ = t} ι_i] ≤ log₂ |Φ| ≤ 12 log₂ m`. -/
theorem sum_infoAt_le {lam0 α γ : ℝ} {r : ℕ} (hN : M.N ≤ 2 * M.F.m ^ 10) (hm2 : 2 ≤ M.F.m)
    (s : Finset ℕ) : ∑ t ∈ s, M.infoAt lam0 α γ r t ≤ 12 * M.L2 := by
  rw [sum_infoAt_eq]
  have h1 : Real.logb 2 (Fintype.card M.Φ) ≤ 12 * M.L2 := by
    have h := M.log_card_le hN hm2
    rw [M.log_m_eq] at h
    unfold Real.logb
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    linarith
  calc _ ≤ M.T.E (fun _ => 12 * M.L2) := M.T.E_mono fun f => by
        refine le_trans (sum_le_sum fun i _ => ?_) ((M.sum_J_le_log f).trans h1)
        split_ifs
        · exact le_rfl
        · exact M.T.infoP_nonneg FlagTree.triv i f
    _ = _ := M.T.E_const _

/-- The expected information of the levels with `Q < T_i ≤ x`, `x ≤ K'`. -/
theorem tail_le {lam0 α γ : ℝ} {r : ℕ} (Q K' : ℕ) {x : ℝ} (hx : x ≤ K') :
    M.T.E (fun f => ∑ i ∈ range (M.stop f),
      if (M.path lam0 α γ r f).HasNext i ∧ (Q : ℝ) < (M.path lam0 α γ r f).Tn i ∧
        (M.path lam0 α γ r f).Tn i ≤ x then M.T.J i f else 0) ≤
      ∑ t ∈ Ioc Q K', M.infoAt lam0 α γ r t := by
  rw [sum_infoAt_eq]
  refine M.T.E_mono fun f => sum_le_sum fun i _ => ?_
  by_cases h : (M.path lam0 α γ r f).HasNext i ∧ (Q : ℝ) < (M.path lam0 α γ r f).Tn i ∧
      (M.path lam0 α γ r f).Tn i ≤ x
  · rw [if_pos h, if_pos ⟨h.1, mem_Ioc.2 ⟨Nat.lt_ceil.2 h.2.1, Nat.ceil_le.2 (h.2.2.trans hx)⟩⟩]
  · rw [if_neg h]
    split_ifs
    · exact M.T.infoP_nonneg FlagTree.triv i f
    · exact le_rfl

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
`TreeModel.infoP_ge_of_good`), `g₀, g` and `Λ₀ ≥ 1` (Proposition 4.5, `ν = c_* g/8`), and a family of
models `M m` (setups of `m` windows for `m ≥ m₁`, with a chosen slope-grid shift) satisfying
`b = m^{-d+o(1)}`, (5.2), Corollary 4.3, (4.3), and a subsequence `φ` such that: for every large `B`
and then every large `K`, along `φ` for large `m` some offset `o < K` has expected number of selected
segments at least `g₀ 𝒩`, `𝒩 = log₂ m / K`.  The bounds `α ≤ 1/2`, `γ < 1`, `r₀ ≥ 1`, `g < 1` are
used by Proposition 3.1. -/
theorem treeModels_exist (hd : dExp < 1) {CA : ℝ → ℝ} {CI CL : ℝ → ℕ → ℝ} (hCL : ∀ ξ b1, 0 ≤ CL ξ b1)
    (hG : GeomHyp (1 / dExp) CA CI CL) :
    ∃ (lam0 α γ g0 g1 Λ : ℝ) (r0 : ℕ),
      0 < lam0 ∧ lam0 < 1 ∧ 0 < α ∧ 0 < γ ∧ 0 < g0 ∧ 0 < g1 ∧ α ≤ 1 / 2 ∧ γ < 1 ∧ 1 ≤ r0 ∧
      g1 < 1 ∧ 1 ≤ Λ ∧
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
          ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K →
            ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∃ o < K,
              g0 * ((M (φ m)).L2 / K) ≤
                (M (φ m)).T.E ((M (φ m)).nsel lam0 α γ r0 K B g1 Λ o) := by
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
  obtain ⟨n, hn'⟩ := exists_nat_div_two_pow_le
    (show 0 < min (β * α1 * c1 / 576) (1 / 2) from lt_min (by positivity) (by norm_num))
  have hn : ((n : ℝ) + 1) / 2 ^ n ≤ β * α1 * c1 / 576 := hn'.trans (min_le_left _ _)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      have h := hn'.trans (min_le_right _ _)
      rw [h0] at h
      norm_num at h
    · exact h0
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = 1 / 2 ^ n := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hκlt : κ < 1 := by
    rw [hκ, div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hκr : 1 ≤ κ * 2 ^ n := by
    rw [hκ, one_div, inv_mul_cancel₀ (by positivity)]
  have hκlog : κ * (1 + Real.logb 2 (1 / κ)) = ((n : ℝ) + 1) / 2 ^ n := by
    rw [hκ, one_div_one_div, ← Real.rpow_natCast, Real.logb_rpow two_pos (by norm_num)]
    ring
  obtain ⟨α, hα⟩ : ∃ x : ℝ, x = α1 / 2 ^ (n + 1) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hαh : α ≤ 1 / 2 := by
    have h1 : α ≤ α1 := by
      rw [hα]; exact div_le_self hα10.le (one_le_pow₀ (by norm_num))
    linarith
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
  -- `g₁`, `ν = c_* g₁/8`
  obtain ⟨g1, hg1⟩ : ∃ x : ℝ, x = min (β * c0 / (32 * a0)) (1 / 2) := ⟨_, rfl⟩
  have hg10 : 0 < g1 := by rw [hg1]; exact lt_min (by positivity) (by norm_num)
  have hg11 : g1 < 1 := by rw [hg1]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hg1c : g1 ≤ β * c0 / (32 * a0) := by rw [hg1]; exact min_le_left _ _
  obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = nuOf α g1 := ⟨_, rfl⟩
  have hν0 : 0 < ν := by
    rw [hν]; unfold nuOf
    have := neg_logb_one_sub_pos hα0 (by linarith)
    positivity
  -- the subsequence on which the information of the levels with `⌈T_i⌉ = t` converges
  let nf : ℕ → ℕ → ℝ := fun m t => (M m).infoAt lam0 α κ n t / (M m).L2
  have hL1 : ∀ m, 1 ≤ (M m).L2 := fun m => (M m).L2_ge_one (hM2 m)
  have hnf0 : ∀ m t, 0 ≤ nf m t := fun m t =>
    div_nonneg ((M m).infoAt_nonneg t) (by linarith [hL1 m])
  have hnfsum : ∀ m T, ∑ t ∈ range T, nf m t ≤ 12 := fun m T => by
    show ∑ t ∈ range T, (M m).infoAt lam0 α κ n t / (M m).L2 ≤ 12
    rw [← Finset.sum_div, div_le_iff₀ (by linarith [hL1 m])]
    exact (M m).sum_infoAt_le (hMN m) (hM2 m) _
  obtain ⟨φ, hφ, hgap⟩ := exists_subseq_tail nf 12 hnf0 hnfsum
  -- `Q` and `Λ₀`
  obtain ⟨Q, hQ⟩ := hgap (β * ν / 64) (by positivity)
  obtain ⟨Λ, hΛ⟩ : ∃ x : ℝ, x = max 1 (max (Q : ℝ) (64 / β)) := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; exact le_max_left _ _
  have hΛQ : (Q : ℝ) ≤ Λ := by rw [hΛ]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hΛβ : 64 / β ≤ Λ := by rw [hΛ]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨lam0, α, κ, β / 8, g1, Λ, n, hlam00, hlam01, hα0, hκ0, by positivity, hg10, hαh, hκlt,
    hn1, hg11, hΛ1, M, m1, ?_, fun m => ⟨hM2 m, hMN m⟩, ?_, ?_, ?_, ?_, φ, hφ, ?_⟩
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
    refine ⟨max (2 ^ Q) (⌈128 * a0 / (c0 * ν * β)⌉₊ + 1), fun B hB =>
      ⟨max (⌈2 * Q / ν⌉₊) (⌈32 * a0 / (c0 * β)⌉₊ + 1), fun K hK => ?_⟩⟩
    have hB1 : 1 ≤ B := le_trans (Nat.le_add_left 1 _) (le_trans (le_max_right _ _) hB)
    have hBR : 128 * a0 / (c0 * ν * β) ≤ (B : ℝ) := by
      have h1 : ((⌈128 * a0 / (c0 * ν * β)⌉₊ + 1 : ℕ) : ℝ) ≤ B := by
        exact_mod_cast le_trans (le_max_right _ _) hB
      have h2 := Nat.le_ceil (128 * a0 / (c0 * ν * β))
      push_cast at h1
      linarith
    have hQB : (Q : ℝ) ≤ 2 * Real.logb 2 B := by
      have h1 : (2 : ℝ) ^ Q ≤ B := by exact_mod_cast le_trans (le_max_left _ _) hB
      have h2 := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
      rw [← Real.rpow_natCast, Real.logb_rpow two_pos (by norm_num)] at h2
      have h3 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      linarith
    have hK1 : 1 ≤ K := le_trans (Nat.le_add_left 1 _) (le_trans (le_max_right _ _) hK)
    have hKpos : 0 < K := hK1
    have hKR0 : (0 : ℝ) < K := by exact_mod_cast hKpos
    have hKR : 32 * a0 / (c0 * β) ≤ (K : ℝ) := by
      have h1 : ((⌈32 * a0 / (c0 * β)⌉₊ + 1 : ℕ) : ℝ) ≤ K := by
        exact_mod_cast le_trans (le_max_right _ _) hK
      have h2 := Nat.le_ceil (32 * a0 / (c0 * β))
      push_cast at h1
      linarith
    have hQν : (Q : ℝ) ≤ ν * K / 2 := by
      have h1 : 2 * Q / ν ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hK)
      rw [div_le_iff₀ hν0] at h1
      linarith
    obtain ⟨m0z, hm0z⟩ := hQ ⌈Λ * K⌉₊
    obtain ⟨C2, hC2⟩ : ∃ x : ℝ, x = K + g1 + g1 * K + 4 + 4 / ν + 4 / (α1 * c1) := ⟨_, rfl⟩
    have hHev : ∀ᶠ m in atTop, (M m).T.E (fun f => ∑ i ∈ range ((M m).stop f), (M m).T.J i f) ≤
        2 * (M m).L2 := by
      filter_upwards [hbev δ2 hδ2, hlogev L02] with m hb hL
      have h := ((M m).cor4_3_bound h17a (hgeo m) hb ((M m).log_card_le (hMN m) (hM2 m)) hL).2.1
      refine h.trans ?_
      unfold TreeModel.Θ
      have h1 := hL1 m
      have h2 : (1 + dExp) / 2 + β / 8 ≤ 2 := by rw [hβ]; linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ (M m).L2 by linarith)
      linarith
    have hφt := hφ.tendsto_atTop
    have hev := (hφt.eventually h16ev).and ((hφt.eventually h17ev).and
      ((hφt.eventually hHev).and (hφt.eventually (hL2ev (32 * C2 / (7 * β))))))
    obtain ⟨m0, hm0⟩ := eventually_atTop.1 hev
    refine ⟨max m0 m0z, fun m hm => ?_⟩
    obtain ⟨h16m, h17m, hHm, hLm⟩ := hm0 m (le_trans (le_max_left _ _) hm)
    have hzm := hm0z m (le_trans (le_max_right _ _) hm)
    have hL1m := hL1 (φ m)
    -- the information of the levels with `Q < T_i ≤ Λ₀ K`
    have hT := (M (φ m)).tail_le (lam0 := lam0) (α := α) (γ := κ) (r := n) Q ⌈Λ * K⌉₊
      (Nat.le_ceil (Λ * K))
    have hT' : ∑ t ∈ Ioc Q ⌈Λ * K⌉₊, (M (φ m)).infoAt lam0 α κ n t ≤
        β * ν / 64 * (M (φ m)).L2 := by
      have h : ∑ t ∈ Ioc Q ⌈Λ * K⌉₊, (M (φ m)).infoAt lam0 α κ n t / (M (φ m)).L2 ≤
        β * ν / 64 := hzm
      rwa [← Finset.sum_div, div_le_iff₀ (by linarith)] at h
    -- the model along the subsequence
    set M' := M (φ m) with hM'
    set L := M'.L2 with hL
    have hL0 : 0 ≤ L := M'.L2_nonneg
    have hΘ : M'.Θ = a0 * L := by rw [ha0]; rfl
    -- good positions
    have hG0 := M'.good_count (r := n) (κ := κ) hlam00 hlam01 hα10 hα11 hκr h16m h17m (h18M (φ m))
    rw [← hα] at hG0
    -- selected segments
    obtain ⟨o, ho, hsel⟩ := M'.segments (lam0 := lam0) (α := α) (γ := κ) (r := n) (B := B)
      (Q := Q) (g := g1) (Λ := Λ) hlam00 hlam01 hKpos hB1 hg10.le (hν ▸ hν0) hΛ0 hQB
      (hν ▸ hQν) hΛQ (hT.trans hT') hHm hG0
    refine ⟨o, ho, ?_⟩
    refine le_trans ?_ hsel
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hKR0]
    -- the arithmetic
    rw [← hc0, ← hc1, ← hν, hΘ]
    -- binary entropy term
    set hh := binEntropy α1 / Real.log 2 with hhh
    have hh1 : hh ≤ 1 := by
      rw [hhh, div_le_one hlog2]; exact Real.binEntropy_le_log_two
    have hhc : hh * (a0 / c0) ≤ β / 8 := by
      have h1 : hh ≤ β / 8 * (c0 / a0) := by
        rw [hhh, div_le_iff₀ hlog2]; exact hα1h
      calc hh * (a0 / c0) ≤ β / 8 * (c0 / a0) * (a0 / c0) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = β / 8 := by field_simp
    have hT0 : hh * (a0 * L / c0 + 1) ≤ β / 8 * L + 1 := by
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
    have hT1 : g1 * (a0 * L / c0 + 1) ≤ β / 32 * L + g1 := by
      have h1 : g1 * (a0 * L / c0) ≤ β * c0 / (32 * a0) * (a0 * L / c0) :=
        mul_le_mul_of_nonneg_right hg1c (by positivity)
      have h2 : β * c0 / (32 * a0) * (a0 * L / c0) = β / 32 * L := by field_simp
      linarith
    have hT2 : (a0 * L / c0 + 1) / K ≤ β / 32 * L + 1 := by
      have h2 : (a0 * L / c0 + 1) / K = (a0 / (c0 * K)) * L + 1 / K := by field_simp
      have h3 : a0 / (c0 * K) ≤ β / 32 := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hKR (show (0 : ℝ) ≤ c0 * β by positivity)
        have e : c0 * β * (32 * a0 / (c0 * β)) = 32 * a0 := by field_simp
        linarith only [this, e]
      have h4 : 1 / (K : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hKR0]; have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
        linarith
      have h5 : (a0 / (c0 * K)) * L ≤ β / 32 * L := mul_le_mul_of_nonneg_right h3 hL0
      linarith
    have hT3 : 2 * L / Λ ≤ β / 32 * L := by
      rw [div_le_iff₀ hΛ0]
      have h1 := mul_le_mul_of_nonneg_left hΛβ (show (0 : ℝ) ≤ β / 32 * L by positivity)
      have h2 : β / 32 * L * (64 / β) = 2 * L := by field_simp; ring
      linarith
    have hT5 : 2 * (β * ν / 64 * L + 2 / (B : ℝ) ^ 2 * (a0 * L / c0 + 1)) / ν ≤
        β / 16 * L + 4 / ν := by
      have hBR1 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
      have hB4 : (B : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
      have hB4' : 128 * a0 / (c0 * ν * β) ≤ (B : ℝ) ^ 2 := hBR.trans hB4
      have hB40 : (0 : ℝ) < (B : ℝ) ^ 2 := by positivity
      have e1 : 2 * (β * ν / 64 * L + 2 / (B : ℝ) ^ 2 * (a0 * L / c0 + 1)) / ν =
          β / 32 * L + (4 * a0 / (c0 * ν * (B : ℝ) ^ 2)) * L + 4 / ν * (1 / (B : ℝ) ^ 2) := by
        field_simp; ring
      have h3 : 4 * a0 / (c0 * ν * (B : ℝ) ^ 2) ≤ β / 32 := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hB4' (show (0 : ℝ) ≤ c0 * ν * β by positivity)
        have e : c0 * ν * β * (128 * a0 / (c0 * ν * β)) = 128 * a0 := by field_simp
        linarith only [this, e]
      have h4 : 4 / ν * (1 / (B : ℝ) ^ 2) ≤ 4 / ν := by
        have : 1 / (B : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one hB40]; exact one_le_pow₀ hBR1
        exact mul_le_of_le_one_right (by positivity) this
      have h5 : (4 * a0 / (c0 * ν * (B : ℝ) ^ 2)) * L ≤ β / 32 * L :=
        mul_le_mul_of_nonneg_right h3 hL0
      linarith
    have hexp : (g1 * K + 1) * ((a0 * L / c0 + 1) / K + 1) =
        g1 * (a0 * L / c0 + 1) + g1 * K + (a0 * L / c0 + 1) / K + 1 := by
      field_simp <;> ring
    have hβd : (1 + dExp) / 2 - dExp - β / 8 = 7 * β / 8 := by rw [hβ]; ring
    have hC2L : C2 ≤ 7 * β / 32 * L := by
      have h1 := hLm
      rw [div_le_iff₀ (by positivity)] at h1
      linarith only [h1]
    rw [hexp, hβd]
    linarith only [hT0, hT18, hT1, hT2, hT3, hT5, hC2L, hC2]

end Halving.SlopeTree
