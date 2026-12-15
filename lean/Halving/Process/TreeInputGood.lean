import Halving.Process.TreeInput
import Halving.Thm2_2.Hyp

/-!
# The input of the process from a tree model: the good position after a selected segment (`Thm2_2.HGood`)

On the inputs `TreeInput.treeInput M σ` of the tree models, if segment `l+1` is selected at the point `p` and the
end cell `c`, then `c` is the slope cell at a good position `d` of a flag `g` with point `p`
(`good_at_dpt`: the selected §4.3 segment ends before a unit containing a good position, good
positions are major, hence unit starts, hence the boundary `dpt`).  The conditioning event
`{P = p, end cell = c}` is the cell `cellP pt d g` of `Segments` (`cF_eq_iff_key`), and the two fine
cells `kL`, `kR` of `GoodAt` (depth `d + 1 + r₀`) are, in the normalised slope
`u = (S - s_c)/|c|`, the intervals `[kL/2^{r₀+1} - k, (kL+1)/2^{r₀+1} - k]` and the same for `kR`
(`u_bounds`), contained in `[0,1]`, at distance at least `γ`, each of conditional probability at
least `α` (`mass_bound`).  Hence `HypGoodPos (treeInput M σ) (min α 1) γ` (`hGood_holds`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace TreeInput

open Finset Process SlopeTree Forks Segments

variable {M : TreeModel} {σ : SegPar}

/-- `Finset.mem_filter` for any decidability instance (taken by unification, not synthesized). -/
theorem mem_filter_any {α : Type*} {p : α → Prop} (inst : DecidablePred p) {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

/-- Two flags have the same end cell after `n` segments iff they have the same slope cell at the
depth of the end cell of one of them. -/
theorem cF_eq_iff_key (n : ℕ) (g f : M.Φ) :
    cF M σ n f = cF M σ n g ↔ M.T.key (dpt M σ n g) f = M.T.key (dpt M σ n g) g := by
  constructor
  · intro h
    have h1 : dpt M σ n f = dpt M σ n g := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [cF] at h2
    rw [h1] at h2
    exact h2
  · intro h
    have hd := dpt_congr h (le_refl (dpt M σ n g))
    unfold cF
    rw [hd, h]

/-- **At a selected segment the end cell lies at a good position**: the selected §4.3 segment
ends before a unit containing a good position; good positions are major, hence unit starts, hence
the boundary `dpt`. -/
theorem good_at_dpt {l : ℕ} {g : M.Φ}
    (hS : (pth M σ g).Sel σ.K σ.Q σ.B σ.g1 σ.e σ.e' (bU σ.o σ.K (l + 1))) :
    M.T.GoodAt M.pt σ.lam0 σ.α σ.γ σ.r0 (dpt M σ (l + 1) g) g := by
  obtain ⟨p, hp, hUp, hgp⟩ := hS.2.2.1
  have hp' : p < M.stop g := hp
  have hmaj : σ.lam0 ≤ M.T.sb p g := hgp.1
  have hst : (pth M σ g).st p :=
    Segments.isStart_of_maj (fun i => M.T.J i g) (fun i => σ.lam0 ≤ M.T.sb i g) hmaj
  rw [dpt_eq_of_start hp' hUp hst]
  exact hgp

/-- The fine cell of depth `d + 1 + r` of a flag in terms of the normalised slope
`u = (S - s_c)/|c|` relative to the cell `c = (d, k)`: `kF ≤ (u + k) 2^{r+1} < kF + 1`. -/
theorem u_bounds (d : ℕ) (k : ℤ) (r : ℕ) (f : M.Φ) {kF : ℤ}
    (hF : M.T.key (d + 1 + r) f = kF) :
    (kF : ℝ) / 2 ^ (r + 1) - k ≤ (M.F.flagSlope f.1 - scA M (d, k)) / wcA (d, k) ∧
      (M.F.flagSlope f.1 - scA M (d, k)) / wcA (d, k) < ((kF : ℝ) + 1) / 2 ^ (r + 1) - k := by
  have e : (M.F.flagSlope f.1 - M.θ) / cw (d + 1 + r) =
      ((M.F.flagSlope f.1 - scA M (d, k)) / wcA (d, k) + k) * 2 ^ (r + 1) := by
    unfold cw scA wcA
    dsimp only
    rw [show d + 1 + r = d + (r + 1) by omega, pow_add]
    field_simp
    ring
  have h : cidx M.θ (d + 1 + r) (M.F.flagSlope f.1) = kF := hF
  rw [cidx, Int.floor_eq_iff, e] at h
  have hP : (0 : ℝ) < 2 ^ (r + 1) := by positivity
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hP]; linarith
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hP]; linarith

/-- **The mass bound**: a subset `t` of the cell `cellP pt d g` (`d` the end cell depth) whose
normalised slopes lie in `U` and whose mass is at least `a` times that of the cell gives the
conditional probability `≥ a` of `U` given the point and the end cell, in the form of
`HypGoodPos`. -/
theorem mass_bound {l : ℕ} {g : M.Φ} {a : ℝ} (ha : 0 ≤ a) (U : Set ℝ) (t : Finset M.Φ)
    (hm : a * M.T.cmP M.pt (dpt M σ (l + 1) g) g ≤ M.T.mass t)
    (ht : ∀ f ∈ t, f ∈ M.T.cellP M.pt (dpt M σ (l + 1) g) g ∧
      (M.F.flagSlope f.1 - scA M (cF M σ (l + 1) g)) / wcA (cF M σ (l + 1) g) ∈ U)
    (s1 s2 : Finset M.Φ)
    (h1 : ∀ f, f ∈ s1 ↔
      (M.pt f = M.pt g ∧ cellA M σ (l + 1) (M.F.flagSlope f.1) = cF M σ (l + 1) g))
    (h2 : ∀ f, (M.pt f = M.pt g ∧ cellA M σ (l + 1) (M.F.flagSlope f.1) = cF M σ (l + 1) g ∧
      (M.F.flagSlope f.1 - scA M (cF M σ (l + 1) g)) / wcA (cF M σ (l + 1) g) ∈ U) → f ∈ s2) :
    a * ∑ f ∈ s1, (treeInput M σ).μ f ≤ ∑ f ∈ s2, (treeInput M σ).μ f := by
  have hcell : ∀ f, f ∈ M.T.cellP M.pt (dpt M σ (l + 1) g) g ↔
      (M.pt f = M.pt g ∧ cellA M σ (l + 1) (M.F.flagSlope f.1) = cF M σ (l + 1) g) := by
    intro f
    rw [M.T.mem_cellP M.pt, cellA_flag, cF_eq_iff_key]
  have e1 : ∑ f ∈ s1, (treeInput M σ).μ f = M.T.cmP M.pt (dpt M σ (l + 1) g) g := by
    unfold FlagTree.cmP FlagTree.mass
    refine Finset.sum_congr ?_ (fun f _ => rfl)
    ext f
    rw [h1 f, hcell f]
  have e2 : ∑ f ∈ s2, (treeInput M σ).μ f = ∑ f ∈ s2, M.T.μ f := rfl
  rw [e1, e2]
  refine hm.trans ?_
  unfold FlagTree.mass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro f hf
    obtain ⟨hc, hu⟩ := ht f hf
    obtain ⟨hp, hcl⟩ := (hcell f).1 hc
    exact h2 f ⟨hp, hcl, hu⟩
  · intro f _ _
    exact (M.T.μ_pos f).le

/-- **`Thm2_2.HGood`**: on the inputs `treeInput M σ` of the tree models, the first position after a selected
segment is good, with `αE = min α 1` and `γE = γ` (`Segments.FlagTree.GoodAt`: the two fine cells of the good
position give the two sets). -/
theorem hGood_holds : Thm2_2.HGood := by
  intro lam0 α γ r0 hl0 hl1 hα hγ
  refine ⟨min α 1, γ, lt_min hα one_pos, min_le_right _ _, hγ, ?_⟩
  intro M σ e1 e2 e3 e4 l p c hsel
  have hsel' : selA M σ (l + 1) p c = true := hsel
  rw [selA, decide_eq_true_iff] at hsel'
  obtain ⟨-, g, rfl, rfl, hS⟩ := hsel'
  have hgood := good_at_dpt hS
  rw [e2, e3, e4] at hgood
  obtain ⟨-, kL, kR, hkL, hkR, hmL, hmR, hgap⟩ := hgood
  obtain ⟨k, hk⟩ : ∃ k, M.T.key (dpt M σ (l + 1) g) g = k := ⟨_, rfl⟩
  rw [hk] at hkL hkR
  have hc : cF M σ (l + 1) g = (dpt M σ (l + 1) g, k) := by
    unfold cF
    rw [hk]
  -- the fine cells
  have hP : (0 : ℝ) < 2 ^ r0 := by positivity
  have hP2 : (2 : ℝ) ^ (r0 + 1) = 2 * 2 ^ r0 := by rw [pow_succ]; ring
  have h2r : (0 : ℤ) < 2 ^ r0 := by positivity
  obtain ⟨hL1, hL2⟩ := Segments.int_div_bounds h2r hkL
  obtain ⟨hR1, hR2⟩ := Segments.int_div_bounds h2r hkR
  have hL1' : 2 * (k : ℝ) * 2 ^ r0 ≤ kL := by exact_mod_cast hL1
  have hL2' : (kL : ℝ) + 1 ≤ 2 * (k : ℝ) * 2 ^ r0 + 2 ^ r0 := by
    exact_mod_cast Int.add_one_le_iff.mpr hL2
  have hR1' : (2 * (k : ℝ) + 1) * 2 ^ r0 ≤ kR := by exact_mod_cast hR1
  have hR2' : (kR : ℝ) + 1 ≤ (2 * (k : ℝ) + 1) * 2 ^ r0 + 2 ^ r0 := by
    exact_mod_cast Int.add_one_le_iff.mpr hR2
  obtain ⟨U1, hU1⟩ : ∃ U : Set ℝ,
      U = Set.Icc ((kL : ℝ) / 2 ^ (r0 + 1) - k) (((kL : ℝ) + 1) / 2 ^ (r0 + 1) - k) := ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ U : Set ℝ,
      U = Set.Icc ((kR : ℝ) / 2 ^ (r0 + 1) - k) (((kR : ℝ) + 1) / 2 ^ (r0 + 1) - k) := ⟨_, rfl⟩
  have hmin : 0 ≤ min α 1 := (lt_min hα one_pos).le
  have hcm : 0 ≤ M.T.cmP M.pt (dpt M σ (l + 1) g) g := (M.T.cmP_pos M.pt _ g).le
  refine ⟨U1, U2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU1]
    rintro u ⟨hu1, hu2⟩
    rw [hP2] at hu1 hu2
    have a1 : (k : ℝ) ≤ kL / (2 * 2 ^ r0) := by rw [le_div_iff₀ (by positivity)]; linarith
    have a2 : ((kL : ℝ) + 1) / (2 * 2 ^ r0) ≤ k + 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    constructor <;> linarith
  · rw [hU2]
    rintro u ⟨hu1, hu2⟩
    rw [hP2] at hu1 hu2
    have a1 : (k : ℝ) ≤ kR / (2 * 2 ^ r0) := by rw [le_div_iff₀ (by positivity)]; linarith
    have a2 : ((kR : ℝ) + 1) / (2 * 2 ^ r0) ≤ k + 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    constructor <;> linarith
  · rw [hU1, hU2]
    rintro u ⟨-, hu2⟩ v ⟨hv1, -⟩
    have hg : γ ≤ ((kR : ℝ) - kL - 1) / 2 ^ (r0 + 1) := by
      rw [le_div_iff₀ (by positivity)]; exact hgap
    have e : ((kR : ℝ) - kL - 1) / 2 ^ (r0 + 1) =
        ((kR : ℝ) / 2 ^ (r0 + 1) - k) - (((kL : ℝ) + 1) / 2 ^ (r0 + 1) - k) := by ring
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · refine mass_bound hmin U1 _ ((mul_le_mul_of_nonneg_right (min_le_left α 1) hcm).trans hmL)
      ?_ _ _ ?_ ?_
    · intro f hf
      rw [mem_filter_any] at hf
      refine ⟨hf.1, ?_⟩
      rw [hc, hU1]
      obtain ⟨b1, b2⟩ := u_bounds (dpt M σ (l + 1) g) k r0 f hf.2
      exact ⟨b1, b2.le⟩
    · intro f
      rw [mem_filter_any]
      simp only [Finset.mem_univ, true_and]
      exact Iff.rfl
    · intro f hf
      rw [mem_filter_any]
      exact ⟨Finset.mem_univ f, hf⟩
  · refine mass_bound hmin U2 _ ((mul_le_mul_of_nonneg_right (min_le_left α 1) hcm).trans hmR)
      ?_ _ _ ?_ ?_
    · intro f hf
      rw [mem_filter_any] at hf
      refine ⟨hf.1, ?_⟩
      rw [hc, hU2]
      obtain ⟨b1, b2⟩ := u_bounds (dpt M σ (l + 1) g) k r0 f hf.2
      exact ⟨b1, b2.le⟩
    · intro f
      rw [mem_filter_any]
      simp only [Finset.mem_univ, true_and]
      exact Iff.rfl
    · intro f hf
      rw [mem_filter_any]
      exact ⟨Finset.mem_univ f, hf⟩

end TreeInput
end Halving
