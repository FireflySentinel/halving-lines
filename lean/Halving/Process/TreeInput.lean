module

public import Halving.SlopeTree
public import Halving.Process
public import Halving.Process.LocalMass

/-!
# The input of the process of §6.1 from a tree model

For a tree model `M : SlopeTree.TreeModel` and the parameters
`σ : SegPar` of the segments (§4.3: `λ₀, α, γ, r₀, K, B, g, Λ₀` and the offset `o`):

* `bM o K l`: the number of the major position before which the path is cut after `l` segments:
  `0` for `l = 0`, and `h + (l - 1) K` with `h = o + 2` (§4.3: cuts just before `i_h, i_{h+K}, …`).
* `dpt M σ l g`: the depth of the end angle cell after `l` segments of the flag `g`: the major
  position `i_{bM l}` of the path of `g` (`Segments.FlagTree.pathOf`), or the stopping level
  `τ = M.stop g` (the depth of `E`) if the path has fewer than `bM l` major positions.  It is a
  stopping time for the slope (`dpt_congr`).
* `cF M σ l g = (dpt, key)`: the end angle cell after `l` segments; `cellA`, `parentA`: the same as
  a function of the slope, and the parent map; `scA`, `wcA`: left end and width of a cell
  (`[θ + 2k/2^d, θ + 2(k+1)/2^d)`).
* `selA`: segment `l+1` is selected iff `l ≥ 1` and, for some flag with the same point and the same
  end cell, the segment ending before `dpt (l+1)` is selected (`PathData.Sel`, Proposition 4.5);
  by `sel_congr` this is the selection of the flag itself (`selA_iff`).
* `treeInput M σ : Process.Input`: points, coordinates and local mass of `M.F`, equally likely flags, the
  point and the slope of a flag, the cells and the selection above.  The local mass is
  `r(I, U) = M.F.r (ocHull I) U` (`ocHull`: order-connected hull); it equals `M.F.r I U` for every
  interval `I` (`treeInput_r_eq`), and with it (5.2) holds for all slope sets, as `Proc.R_eq5_2` requires.

Results for every process `π` with `π.toInput = treeInput M σ`:
* `hyp_A`: `Proc.Hyp` (given `1 ≤ π.A`);
* `sel_iff_A`: `π.selected l g ↔ 1 ≤ l ∧ (path of g).Sel … (dpt (l+1) g)`;
* `R_eq5_2_A`: `Proc.R_eq5_2 d L E52` from (5.2) for intervals (the form of `SlopeTree.treeModels_exist`);
* `exists_rdata_A`: the local masses `Rectangles.SegModel.RData` (constants independent of the model);
* `sum_sel_ge`, `Nsel_ge`: the expected number of selected segments of the process is at least the
  expected number `M.nsel` of selected segments of the tree model with the offset `o`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace TreeInput

open Finset Process SlopeTree Flags Forks Segments

/-! ## The order-connected hull -/

/-- The order-connected hull of a set of reals. -/
def ocHull (I : Set ℝ) : Set ℝ := {s | ∃ a ∈ I, ∃ b ∈ I, a ≤ s ∧ s ≤ b}

theorem subset_ocHull (I : Set ℝ) : I ⊆ ocHull I := fun s hs => ⟨s, hs, s, hs, le_rfl, le_rfl⟩

theorem ordConnected_ocHull (I : Set ℝ) : (ocHull I).OrdConnected := by
  refine Set.ordConnected_iff.2 fun x hx y hy _ z hz => ?_
  obtain ⟨a, ha, -, -, hax, -⟩ := hx
  obtain ⟨-, -, b, hb, -, hyb⟩ := hy
  exact ⟨a, ha, b, hb, hax.trans hz.1, hz.2.trans hyb⟩

theorem ocHull_eq {I : Set ℝ} (hI : I.OrdConnected) : ocHull I = I := by
  refine Set.Subset.antisymm (fun s hs => ?_) (subset_ocHull I)
  obtain ⟨a, ha, b, hb, h1, h2⟩ := hs
  exact hI.out ha hb ⟨h1, h2⟩

/-! ## Dyadic slope cells -/

/-- Equal cells at a depth give equal cells at every smaller depth. -/
theorem cidx_coarse_add (θ x y : ℝ) (d : ℕ) :
    ∀ k : ℕ, cidx θ (d + k) x = cidx θ (d + k) y → cidx θ d x = cidx θ d y
  | 0, h => h
  | k + 1, h => cidx_coarse_add θ x y d k (by
      rw [← cidx_succ θ (d + k) x, ← cidx_succ θ (d + k) y]
      exact congrArg (· / 2) h)

theorem cidx_coarse (θ x y : ℝ) {d d' : ℕ} (hdd : d ≤ d') (h : cidx θ d' x = cidx θ d' y) :
    cidx θ d x = cidx θ d y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdd
  exact cidx_coarse_add θ x y d k h

/-! ## Parameters and segment boundaries -/

/-- The parameters of the segments of the tree model (§4.3, Proposition 4.5): the threshold `λ₀` of the
major positions, the good positions `GoodAt pt λ₀ α γ r₀`, the number `K` of major positions of a
complete segment, the interval length `B` of (3.4), the proportion `g` of good positions, the bound
`Λ₀` of Proposition 4.5 and the offset `o` (`h = o + 2`). -/
structure SegPar where
  lam0 : ℝ
  α : ℝ
  γ : ℝ
  r0 : ℕ
  K : ℕ
  B : ℕ
  g1 : ℝ
  Lam : ℝ
  o : ℕ

/-- The number of the major position before which the path is cut after `l` segments:
`b_0 = 0`, `b_l = h + (l - 1) K` with `h = o + 2`. -/
def bM (o K : ℕ) (l : ℕ) : ℕ := if l = 0 then 0 else o + 2 + (l - 1) * K

theorem bM_zero (o K : ℕ) : bM o K 0 = 0 := by simp [bM]

theorem bM_succ (o K l : ℕ) : bM o K (l + 1) = o + 2 + l * K := by simp [bM]

theorem bM_succ_succ (o K l : ℕ) : bM o K (l + 1 + 1) = bM o K (l + 1) + K := by
  rw [bM_succ, bM_succ]; ring

theorem bM_mono (o K l : ℕ) : bM o K l ≤ bM o K (l + 1) := by
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h; rw [bM_zero]; exact Nat.zero_le _
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [bM_succ, bM_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right K (Nat.le_succ m)) _

theorem bM_le_of_le (o K : ℕ) {l l' : ℕ} (h : l ≤ l') : bM o K l ≤ bM o K l' :=
  monotone_nat_of_le_succ (bM_mono o K) h

variable (M : TreeModel) (σ : SegPar)

/-- The path of a flag (`Segments.FlagTree.pathOf`, the tree model). -/
abbrev pth (g : M.Φ) : PathData := M.path σ.lam0 σ.α σ.γ σ.r0 g

/-- The predicate whose first witness is the depth of the boundary after `l` segments. -/
def bpred (l : ℕ) (g : M.Φ) (i : ℕ) : Prop :=
  M.stop g ≤ i ∨ bM σ.o σ.K l ≤ (pth M σ g).mc (i + 1)

theorem bpred_ex (l : ℕ) (g : M.Φ) : ∃ i, bpred M σ l g i := ⟨M.stop g, Or.inl le_rfl⟩

/-- **The depth of the end angle cell after `l` segments**: the major position `i_{b_l}` of the
path, or the stopping level `τ` (the depth of `E`) when the path has fewer than `b_l` major
positions. -/
def dpt (l : ℕ) (g : M.Φ) : ℕ := Nat.find (bpred_ex M σ l g)

variable {M σ}

theorem dpt_spec (l : ℕ) (g : M.Φ) : bpred M σ l g (dpt M σ l g) := Nat.find_spec (bpred_ex M σ l g)

theorem dpt_min {l : ℕ} {g : M.Φ} {i : ℕ} (h : i < dpt M σ l g) : ¬ bpred M σ l g i :=
  Nat.find_min (bpred_ex M σ l g) h

theorem dpt_le {l : ℕ} {g : M.Φ} {i : ℕ} (h : bpred M σ l g i) : dpt M σ l g ≤ i :=
  Nat.find_min' (bpred_ex M σ l g) h

theorem dpt_le_stop (l : ℕ) (g : M.Φ) : dpt M σ l g ≤ M.stop g := dpt_le (Or.inl le_rfl)

/-- Below the stopping level, the boundary after `l` segments is at most `i` iff at least `b_l`
major positions lie in `[0, i]`. -/
theorem dpt_le_iff {l : ℕ} {g : M.Φ} {i : ℕ} (hi : i < M.stop g) :
    dpt M σ l g ≤ i ↔ bM σ.o σ.K l ≤ (pth M σ g).mc (i + 1) := by
  constructor
  · intro h
    rcases dpt_spec (σ := σ) l g with h1 | h1
    · omega
    · exact h1.trans ((pth M σ g).mc_mono (by omega))
  · intro h; exact dpt_le (Or.inr h)

theorem dpt_zero (g : M.Φ) : dpt M σ 0 g = 0 :=
  Nat.le_zero.1 (dpt_le (Or.inr (by rw [bM_zero]; exact Nat.zero_le _)))

theorem dpt_mono (l : ℕ) (g : M.Φ) : dpt M σ l g ≤ dpt M σ (l + 1) g := by
  apply dpt_le
  rcases dpt_spec (σ := σ) (l + 1) g with h | h
  · exact Or.inl h
  · exact Or.inr ((bM_mono _ _ l).trans h)

theorem dpt_mono' {l l' : ℕ} (h : l ≤ l') (g : M.Φ) : dpt M σ l g ≤ dpt M σ l' g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (dpt_mono (σ := σ) _ g)

/-- **The boundary depth is a stopping time**: it is determined by the slope cell at any depth
`D` beyond it. -/
theorem dpt_congr {l D : ℕ} {g g' : M.Φ} (h : M.T.key D g' = M.T.key D g)
    (hd : dpt M σ l g ≤ D) : dpt M σ l g' = dpt M σ l g := by
  have hk : ∀ i ≤ D, M.T.key i g' = M.T.key i g := fun i hi => M.T.key_eq_of_le hi h
  have hτ : ∀ i ≤ D, (i < M.stop g' ↔ i < M.stop g) := fun i hi => M.isStop i g g' (hk i hi)
  have hU : ∀ i ≤ D, (pth M σ g).mc (i + 1) = (pth M σ g').mc (i + 1) := fun i hi =>
    (M.T.mc_congr M.stop σ.lam0 (M.good σ.lam0 σ.α σ.γ σ.r0) h (by omega)).symm
  apply le_antisymm
  · apply dpt_le
    rcases dpt_spec (σ := σ) l g with h1 | h1
    · left
      by_contra h2
      have h3 := (hτ _ hd).1 (not_le.1 h2)
      omega
    · right
      rw [← hU _ hd]; exact h1
  · by_contra hlt
    have hlt' : dpt M σ l g' < dpt M σ l g := not_le.1 hlt
    have hmin := dpt_min hlt'
    have hD : dpt M σ l g' ≤ D := hlt'.le.trans hd
    rcases dpt_spec (σ := σ) l g' with h1 | h1
    · apply hmin; left
      by_contra h2
      have h3 := (hτ _ hD).2 (not_le.1 h2)
      omega
    · apply hmin; right
      rw [hU _ hD]; exact h1

/-- When the path has fewer than `b_l` major positions, the boundary after `l` segments is the
stopping level. -/
theorem dpt_eq_stop {l : ℕ} {g : M.Φ} (h : (pth M σ g).nM < bM σ.o σ.K l) :
    dpt M σ l g = M.stop g := by
  apply le_antisymm (dpt_le_stop l g)
  by_contra hlt'
  have hlt : dpt M σ l g < M.stop g := not_le.1 hlt'
  rcases dpt_spec (σ := σ) l g with h1 | h1
  · omega
  · have h2 := (pth M σ g).mc_mono (show dpt M σ l g + 1 ≤ M.stop g by omega)
    have e : (pth M σ g).nM = (pth M σ g).mc (M.stop g) := rfl
    omega

/-- The major position `i_{b_l}` below the stopping level is the boundary after `l` segments. -/
theorem dpt_eq_of_maj {l : ℕ} {g : M.Φ} {p : ℕ} (hp : p < M.stop g) (hmaj : (pth M σ g).maj p)
    (hmc : (pth M σ g).mc p + 1 = bM σ.o σ.K l) : dpt M σ l g = p := by
  apply le_antisymm (dpt_le (Or.inr (by rw [(pth M σ g).mc_succ_of_maj hmaj]; omega)))
  by_contra hlt'
  have hlt : dpt M σ l g < p := not_le.1 hlt'
  rcases dpt_spec (σ := σ) l g with h1 | h1
  · omega
  · have := (pth M σ g).mc_mono (show dpt M σ l g + 1 ≤ p by omega)
    omega

/-- **A boundary below the stopping level is a major position**: if `b_l ≥ 1` and
`dpt l g < τ`, then `dpt l g = i_{b_l}`. -/
theorem dpt_maj {l : ℕ} {g : M.Φ} (hl : 1 ≤ bM σ.o σ.K l) (hlt : dpt M σ l g < M.stop g) :
    (pth M σ g).maj (dpt M σ l g) ∧ (pth M σ g).mc (dpt M σ l g) + 1 = bM σ.o σ.K l := by
  have h1 : bM σ.o σ.K l ≤ (pth M σ g).mc (dpt M σ l g + 1) := by
    rcases dpt_spec (σ := σ) l g with h | h
    · omega
    · exact h
  have h2 : (pth M σ g).mc (dpt M σ l g) < bM σ.o σ.K l := by
    rcases Nat.eq_zero_or_pos (dpt M σ l g) with h0 | h0
    · rw [h0, (pth M σ g).mc_zero]; omega
    · have hmin := dpt_min (σ := σ) (show dpt M σ l g - 1 < dpt M σ l g by omega)
      unfold bpred at hmin
      push Not at hmin
      rw [Nat.sub_add_cancel h0] at hmin
      exact hmin.2
  have h3 := (pth M σ g).mc_succ (dpt M σ l g)
  by_cases hm : (pth M σ g).maj (dpt M σ l g)
  · rw [if_pos hm] at h3
    exact ⟨hm, by omega⟩
  · rw [if_neg hm] at h3
    omega

/-! ## End angle cells -/

variable (M σ)

/-- **The end angle cell after `l` segments** of a flag: its depth and the key of the slope there. -/
def cF (l : ℕ) (g : M.Φ) : ℕ × ℤ := (dpt M σ l g, M.T.key (dpt M σ l g) g)

theorem key_eq (i : ℕ) (g : M.Φ) : M.T.key i g = cidx M.θ i (M.F.flagSlope g.1) := rfl

theorem key_zero (g : M.Φ) : M.T.key 0 g = 0 := cidx_zero (M.C.rootS g).1 (M.C.rootS g).2

variable {M σ}

theorem cF_zero (g : M.Φ) : cF M σ 0 g = (0, 0) := by
  simp only [cF, dpt_zero, key_zero]

theorem cF_zero_of_succ {l : ℕ} {g : M.Φ} (h : cF M σ (l + 1) g = (0, 0)) :
    cF M σ l g = (0, 0) := by
  have h1 : dpt M σ (l + 1) g = 0 := congrArg Prod.fst h
  have h0 : dpt M σ l g = 0 := by have := dpt_mono (σ := σ) l g; omega
  simp only [cF, h0, key_zero]

theorem cF_congr {l : ℕ} {g g' : M.Φ} (h : cF M σ (l + 1) g' = cF M σ (l + 1) g) :
    cF M σ l g' = cF M σ l g := by
  have h1 : dpt M σ (l + 1) g' = dpt M σ (l + 1) g := congrArg Prod.fst h
  have h2 : M.T.key (dpt M σ (l + 1) g) g' = M.T.key (dpt M σ (l + 1) g) g := by
    have := congrArg Prod.snd h
    dsimp only [cF] at this
    rw [h1] at this
    exact this
  have hd := dpt_congr h2 (dpt_mono (σ := σ) l g)
  simp only [cF]
  rw [hd, M.T.key_eq_of_le (dpt_mono (σ := σ) l g) h2]

variable (M σ)

/-- The end angle cell after `l` segments as a function of the slope (flags have distinct slopes;
other slopes get the root cell). -/
def cellA (l : ℕ) (s : ℝ) : ℕ × ℤ :=
  if h : ∃ g : M.Φ, M.F.flagSlope g.1 = s then cF M σ l h.choose else (0, 0)

/-- The parent map: the end cell after `l` segments from the end cell after `l + 1`. -/
def parentA (l : ℕ) (c : ℕ × ℤ) : ℕ × ℤ :=
  if h : ∃ g : M.Φ, cF M σ (l + 1) g = c then cF M σ l h.choose else (0, 0)

/-- Left end of the cell `(d, k)`: `θ + 2k/2^d`. -/
def scA (c : ℕ × ℤ) : ℝ := M.θ + 2 * (c.2 : ℝ) / 2 ^ c.1

/-- Width of the cell `(d, k)`: `2/2^d`. -/
def wcA (c : ℕ × ℤ) : ℝ := 2 / 2 ^ c.1

/-- The slope interval of a cell. -/
def IcA (c : ℕ × ℤ) : Set ℝ := Set.Ico (scA M c) (scA M c + wcA c)

/-- **The selection** of segment `k` (`k ≥ 2`) at the point `p` with end cell `c`: some flag with
point `p` and end cell `c` after `k` segments has the segment ending before `dpt k` selected
(Proposition 4.5, `ν = c_* g/8`). -/
def selA (k : ℕ) (p : Fin M.N) (c : ℕ × ℤ) : Bool :=
  decide (2 ≤ k ∧ ∃ g : M.Φ, M.pt g = p ∧ cF M σ k g = c ∧
    (pth M σ g).Sel σ.K σ.B σ.g1 (nuOf σ.α σ.g1) σ.Lam (dpt M σ k g))

variable {M σ}

theorem cellA_flag (l : ℕ) (g : M.Φ) : cellA M σ l (M.F.flagSlope g.1) = cF M σ l g := by
  have hex : ∃ g' : M.Φ, M.F.flagSlope g'.1 = M.F.flagSlope g.1 := ⟨g, rfl⟩
  rw [cellA, dif_pos hex]
  have : hex.choose = g := flagSlope_inj M.F hex.choose_spec
  rw [this]

theorem parentA_cF (l : ℕ) (g : M.Φ) : parentA M σ l (cF M σ (l + 1) g) = cF M σ l g := by
  have hex : ∃ g' : M.Φ, cF M σ (l + 1) g' = cF M σ (l + 1) g := ⟨g, rfl⟩
  rw [parentA, dif_pos hex]
  exact cF_congr hex.choose_spec

theorem cellA_zero (s : ℝ) : cellA M σ 0 s = (0, 0) := by
  unfold cellA
  split_ifs with h
  · exact cF_zero _
  · rfl

theorem cellA_parent (l : ℕ) (s : ℝ) : cellA M σ l s = parentA M σ l (cellA M σ (l + 1) s) := by
  by_cases h : ∃ g : M.Φ, M.F.flagSlope g.1 = s
  · obtain ⟨g, rfl⟩ := h
    rw [cellA_flag, cellA_flag, parentA_cF]
  · simp only [cellA, dif_neg h]
    unfold parentA
    split_ifs with h'
    · exact (cF_zero_of_succ h'.choose_spec).symm
    · rfl

theorem wcA_pos (c : ℕ × ℤ) : 0 < wcA c := by unfold wcA; positivity

theorem mem_IcA_iff (c : ℕ × ℤ) (s : ℝ) : s ∈ IcA M c ↔ cidx M.θ c.1 s = c.2 := by
  have hw : (0 : ℝ) < cw c.1 := by unfold cw; positivity
  have e1 : scA M c = M.θ + (c.2 : ℝ) * cw c.1 := by unfold scA cw; ring
  have e2 : wcA c = cw c.1 := rfl
  rw [IcA, e1, e2, Set.mem_Ico, cidx, Int.floor_eq_iff, le_div_iff₀ hw, div_lt_iff₀ hw]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem mem_IcA_cF (l : ℕ) (g : M.Φ) : M.F.flagSlope g.1 ∈ IcA M (cF M σ l g) :=
  (mem_IcA_iff _ _).2 rfl

theorem cF_eq_of_mem {l : ℕ} {g g' : M.Φ} (hd : dpt M σ l g ≤ dpt M σ l g') {s : ℝ}
    (hs : s ∈ IcA M (cF M σ l g)) (hs' : s ∈ IcA M (cF M σ l g')) : cF M σ l g' = cF M σ l g := by
  rw [mem_IcA_iff] at hs hs'
  dsimp only [cF] at hs hs'
  have h1 : M.T.key (dpt M σ l g) g' = M.T.key (dpt M σ l g) g :=
    (cidx_coarse M.θ s (M.F.flagSlope g'.1) hd hs').symm.trans hs
  have h2 := dpt_congr h1 (le_refl (dpt M σ l g))
  simp only [cF]
  rw [h2, h1]

theorem cell_disj_A (l : ℕ) (g g' : M.Φ)
    (h : cellA M σ l (M.F.flagSlope g.1) ≠ cellA M σ l (M.F.flagSlope g'.1)) :
    Disjoint (IcA M (cellA M σ l (M.F.flagSlope g.1)))
      (IcA M (cellA M σ l (M.F.flagSlope g'.1))) := by
  rw [cellA_flag, cellA_flag] at h ⊢
  rw [Set.disjoint_left]
  intro s hs hs'
  rcases le_total (dpt M σ l g) (dpt M σ l g') with hd | hd
  · exact h (cF_eq_of_mem hd hs hs').symm
  · exact h (cF_eq_of_mem hd hs' hs)

theorem cell_nest_A (l : ℕ) (g : M.Φ) :
    IcA M (cellA M σ (l + 1) (M.F.flagSlope g.1)) ⊆ IcA M (cellA M σ l (M.F.flagSlope g.1)) := by
  rw [cellA_flag, cellA_flag]
  intro s hs
  rw [mem_IcA_iff] at hs ⊢
  dsimp only [cF] at hs ⊢
  exact cidx_coarse M.θ s (M.F.flagSlope g.1) (dpt_mono (σ := σ) l g) hs

/-! ## The selection -/

/-- **The selection of the process is that of the tree model**: segment `l+1` of `g` is selected iff
`l ≥ 1` and the segment ending before `dpt (l+1) g` is selected (`Segments.FlagTree.sel_congr`: the
selection only depends on the point and the slope cell at the end of the segment, which is the
end cell). -/
theorem selA_iff (l : ℕ) (g : M.Φ) :
    selA M σ (l + 1) (M.pt g) (cellA M σ (l + 1) (M.F.flagSlope g.1)) = true ↔
      1 ≤ l ∧ (pth M σ g).Sel σ.K σ.B σ.g1 (nuOf σ.α σ.g1) σ.Lam (dpt M σ (l + 1) g) := by
  rw [cellA_flag, selA, decide_eq_true_iff]
  constructor
  · rintro ⟨hl, g', hP, hc, hS⟩
    refine ⟨by omega, ?_⟩
    have hd : dpt M σ (l + 1) g' = dpt M σ (l + 1) g := congrArg Prod.fst hc
    have hk : M.T.key (dpt M σ (l + 1) g') g = M.T.key (dpt M σ (l + 1) g') g' := by
      have := congrArg Prod.snd hc
      dsimp only [cF] at this
      rw [hd] at this ⊢
      exact this.symm
    have hmem : g ∈ M.T.cellP M.pt (dpt M σ (l + 1) g') g' := (M.T.mem_cellP M.pt).2 ⟨hP.symm, hk⟩
    have key := M.T.sel_congr M.pt M.stop M.isStop σ.lam0 (M.good σ.lam0 σ.α σ.γ σ.r0)
      (fun i ω ω' h => M.T.goodAt_congr M.pt σ.lam0 σ.α σ.γ σ.r0 h) hmem σ.K σ.B σ.g1
      (nuOf σ.α σ.g1) σ.Lam
    rw [← hd]
    exact key.2 hS
  · rintro ⟨hl, hS⟩
    exact ⟨by omega, g, rfl, rfl, hS⟩

/-! ## The input -/

variable (M σ)

/-- **The input of the process of §6.1 on a tree model.** -/
def treeInput : Input M.N M.Φ (ℕ × ℤ) where
  x := M.F.x
  y := M.F.y
  xy_inj := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact M.F.hx h.1
  μ := fun _ => 1 / (Fintype.card M.Φ : ℝ)
  μ_pos := fun _ => one_div_pos.2 M.card_pos
  μ_sum := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel M.card_pos.ne']
  P := M.pt
  S := fun g => M.F.flagSlope g.1
  cell := cellA M σ
  parent := parentA M σ
  cell_parent := cellA_parent
  cell_zero := fun s s' => by rw [cellA_zero, cellA_zero]
  sc := scA M
  wc := wcA
  sel := selA M σ
  r := fun I U => M.F.r (ocHull I) U

variable {M σ}

/-- On intervals the local mass of the input is that of the flag setup. -/
theorem treeInput_r_eq {I : Set ℝ} (hI : I.OrdConnected) (U : Finset (Fin M.N)) :
    (treeInput M σ).r I U = M.F.r I U := by
  show M.F.r (ocHull I) U = M.F.r I U
  rw [ocHull_eq hI]

/-! ## The process on the input -/

section Proc

variable (π : Proc M.N M.Φ (ℕ × ℤ))

/-- **`Proc.Hyp`** for every process on the input (aspect ratio `A ≥ 1`). -/
theorem hyp_A (hI : π.toInput = treeInput M σ) (hA : 1 ≤ π.A) : π.Hyp := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  exact
    { x_mem := fun p => ⟨(M.hx p).1.le, (M.hx p).2⟩
      A_ge := hA
      wc_pos := fun c => wcA_pos c
      mem_cell := fun l g => by
        show M.F.flagSlope g.1 ∈ IcA M (cellA M σ l (M.F.flagSlope g.1))
        rw [cellA_flag]; exact mem_IcA_cF l g
      cell_disj := fun l g g' h => cell_disj_A l g g' h
      cell_nest := fun l g => cell_nest_A l g }

/-- The coordinates, points, slopes, masses and cell geometry of a process on the input (for
`Packing.pt_mass_le`, `Packing.ell_le_tree` and the like). -/
theorem fields_A (hI : π.toInput = treeInput M σ) :
    π.x = M.F.x ∧ π.y = M.F.y ∧ π.P = M.pt ∧ π.S = (fun f => M.F.flagSlope f.1) ∧
      π.μ = (fun _ => 1 / (Fintype.card M.Φ : ℝ)) ∧ π.sc = scA M ∧ π.wc = wcA := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The selection of the process is that of the tree model.** -/
theorem sel_iff_A (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    π.selected l g ↔
      1 ≤ l ∧ (pth M σ g).Sel σ.K σ.B σ.g1 (nuOf σ.α σ.g1) σ.Lam (dpt M σ (l + 1) g) := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  exact selA_iff l g

/-- The end cell after `l` segments of a flag in the process. -/
theorem cell_A (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    π.cell l (π.S g) = cF M σ l g := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  exact cellA_flag l g

/-- **(5.2) for events of the process** (`Proc.R_eq5_2`), from (5.2) for intervals in the form of
`SlopeTree.treeModels_exist` (`Flags.lemma2_4_lemma5_1_eq5_2`). -/
theorem R_eq5_2_A (hI : π.toInput = treeInput M σ) {d L E52 : ℝ}
    (h52 : ∀ (I : Set ℝ), I.OrdConnected → ∀ (U : Finset (Fin M.N)) (E : Finset (ℕ × Fin M.N)),
      (∀ f ∈ E, f ∈ M.F.flags → M.F.flagSlope f ∈ I ∧ f.2 ∈ U) → 0 < M.F.prob E →
      -Real.logb 2 (M.F.r I U) ≤ d * (-Real.logb 2 (M.F.prob E)) +
        (1 - d) * max (-Real.logb 2 (M.F.prob E) - L) 0 + E52) :
    π.R_eq5_2 d L E52 := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  intro I U E hE hpos
  set E' : Finset (ℕ × Fin M.N) := E.map (Function.Embedding.subtype _) with hE'
  have hprob : M.F.prob E' = ∑ g ∈ E, (1 / (Fintype.card M.Φ : ℝ)) := by
    have hsub : E' ∩ M.F.flags = E' := by
      apply Finset.inter_eq_left.2
      intro f hf
      obtain ⟨g, -, rfl⟩ := Finset.mem_map.1 hf
      exact g.2
    unfold FlagSetup.prob
    rw [hsub, Finset.card_map, sum_const, nsmul_eq_mul, M.card_Φ]
    push_cast
    ring
  have hE'' : ∀ f ∈ E', f ∈ M.F.flags → M.F.flagSlope f ∈ ocHull I ∧ f.2 ∈ U := by
    intro f hf _
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hf
    obtain ⟨h1, h2⟩ := hE g hg
    exact ⟨subset_ocHull I h1, h2⟩
  have hpos' : 0 < M.F.prob E' := by rw [hprob]; exact hpos
  have := h52 (ocHull I) (ordConnected_ocHull I) U E' hE'' hpos'
  rw [hprob] at this
  exact this

end Proc

/-- **The local masses** (`Rectangles.SegModel.RData`) of every process on the inputs `treeInput`: with
`q > p ≥ 1` and (2.1) (`Flags.Prop_eq2_1 p`) the constants `C_q, C_v, C₈ > 0` do not depend on the
model, the segment parameters or the process. -/
theorem exists_rdata_A {p q : ℝ} (hp : 1 ≤ p) (h4 : Prop_eq2_1 p) (hq : p < q) :
    ∃ Cq Cv C8 : ℝ, 0 < Cq ∧ 0 < Cv ∧ 0 < C8 ∧
      ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ →
        π.Hyp → ∃ R : π.model.RData q Cq Cv C8, R.rr = π.rr := by
  obtain ⟨Cq, hCq, h10⟩ := flag_R_eq5_1 hp h4 hq
  obtain ⟨Cv, hCv, h13⟩ := flag_R_eq5_4
  obtain ⟨C8, hC8, h12⟩ := flag_R_eq5_3
  refine ⟨Cq, Cv, C8, hCq, hCv, hC8, fun M σ π hI hH => ?_⟩
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  refine ⟨Proc.rdata _ hH ?_ ?_ ?_ ?_ ?_, rfl⟩
  · intro U I hI ι _ J hJ hJI hdisj
    have := h10 M.F U I hI ι J hJ hJI hdisj
    have e : ∀ i, ocHull (J i) = J i := fun i => ocHull_eq (hJ i)
    dsimp only [treeInput]
    simp only [e, ocHull_eq hI]
    exact this
  · intro I hI sI θ' hθ U x0 ρ hU A hA hθρ c0 K
    have := h13 M.F I hI sI θ' hθ U x0 ρ hU A hA hθρ c0 K
    dsimp only [treeInput]
    rw [ocHull_eq hI]
    exact this
  · intro I hI sI θ' hθ U X Y hX hY
    have := h12 M.F I hI sI θ' hθ U X Y hX hY
    dsimp only [treeInput]
    rw [ocHull_eq hI]
    exact this
  · intro g I U hS hP
    exact flag_r_pos M.F g.2 (subset_ocHull I hS) hP
  · intro s
    exact flag_r_le_one M.F _

/-! ## The number of selected segments -/

section Count

variable (π : Proc M.N M.Φ (ℕ × ℤ))

/-- Pathwise: the number of selected segments among the first `n` of the process is at least the
number `M.nsel` of selected segments of the tree model that are complete segments for the offset
`o`, once the path has fewer than `b_n` major positions.  A selected segment ending before
`i_s` with `s - 2 = o + l K` is segment `l + 1` of the process. -/
theorem sum_sel_ge (hI : π.toInput = treeInput M σ) (hK : 0 < σ.K) (n : ℕ) (g : M.Φ)
    (hn : (pth M σ g).nM < bM σ.o σ.K n) :
    M.nsel σ.lam0 σ.α σ.γ σ.r0 σ.K σ.B σ.g1 σ.Lam σ.o g ≤
      ∑ l ∈ range n, (if π.selected l g then (1 : ℝ) else 0) := by
  set D := pth M σ g with hD
  set A := (range D.n).filter fun p =>
    D.Sel σ.K σ.B σ.g1 (nuOf σ.α σ.g1) σ.Lam p ∧ (D.mc p - 1) % σ.K = σ.o with hA
  set Cs := (range n).filter fun l => π.selected l g with hCs
  have hnsel : M.nsel σ.lam0 σ.α σ.γ σ.r0 σ.K σ.B σ.g1 σ.Lam σ.o g = (A.card : ℝ) := rfl
  have hsum : ∑ l ∈ range n, (if π.selected l g then (1 : ℝ) else 0) = (Cs.card : ℝ) := by
    rw [hCs, Finset.sum_boole]
  -- the segment number of a selected end
  have key : ∀ p ∈ A, D.maj p ∧ 1 ≤ (D.mc p - 1) / σ.K ∧
      bM σ.o σ.K ((D.mc p - 1) / σ.K + 1) = D.mc p + 1 := by
    intro p hp
    rw [hA, mem_filter] at hp
    obtain ⟨-, ⟨-, hgp, hmc, -⟩, hmod⟩ := hp
    have hdm := Nat.mod_add_div (D.mc p - 1) σ.K
    rw [hmod] at hdm
    refine ⟨hgp.1, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le hK).2 (by omega)
    · rw [bM_succ]
      have : (D.mc p - 1) / σ.K * σ.K = σ.K * ((D.mc p - 1) / σ.K) := mul_comm _ _
      omega
  have hAC : A.card ≤ Cs.card := by
    apply Finset.card_le_card_of_injOn (fun p => (D.mc p - 1) / σ.K)
    · intro p hp0
      have hp : p ∈ A := hp0
      obtain ⟨hmaj, hl, hb⟩ := key p hp
      rw [hA, mem_filter, mem_range] at hp
      obtain ⟨hpn, hS, -⟩ := hp
      have hdpt : dpt M σ ((D.mc p - 1) / σ.K + 1) g = p :=
        dpt_eq_of_maj hpn hmaj hb.symm
      show (D.mc p - 1) / σ.K ∈ Cs
      rw [hCs, mem_filter, mem_range]
      refine ⟨?_, (sel_iff_A π hI _ g).2 ⟨hl, by rw [hdpt]; exact hS⟩⟩
      by_contra hge
      have h1 := bM_le_of_le σ.o σ.K (show n ≤ (D.mc p - 1) / σ.K + 1 by omega)
      have h2 := D.mc_mono (show p + 1 ≤ D.n by exact hpn)
      rw [D.mc_succ_of_maj hmaj] at h2
      have e : D.nM = D.mc D.n := rfl
      omega
    · intro p hp0 p' hp0' he
      have hp : p ∈ A := hp0
      have hp' : p' ∈ A := hp0'
      obtain ⟨hmaj, -, hb⟩ := key p hp
      obtain ⟨hmaj', -, hb'⟩ := key p' hp'
      simp only at he
      rw [he] at hb
      exact D.eq_of_mc_eq hmaj hmaj' (by omega)
  rw [hnsel, hsum]
  exact_mod_cast hAC

/-- **The expected number of selected segments** of the process (`Packing.Nsel π n`, written out) is
at least the expectation of `M.nsel` (the tree model, `SlopeTree.treeModels_exist`). -/
theorem Nsel_ge (hI : π.toInput = treeInput M σ) (hK : 0 < σ.K) (n : ℕ)
    (hn : ∀ g, (pth M σ g).nM < bM σ.o σ.K n) :
    M.T.E (M.nsel σ.lam0 σ.α σ.γ σ.r0 σ.K σ.B σ.g1 σ.Lam σ.o) ≤
      ∑ g, π.μ g * ∑ l ∈ range n, (if π.selected l g then (1 : ℝ) else 0) := by
  have hμ : ∀ g, π.μ g = M.T.μ g := by
    intro g
    rw [show π.μ = (treeInput M σ).μ from congrArg Input.μ hI]
    rfl
  unfold FlagTree.E
  refine sum_le_sum fun g _ => ?_
  rw [hμ g]
  exact mul_le_mul_of_nonneg_left (sum_sel_ge π hI hK n g (hn g)) (M.T.μ_pos g).le

end Count


/-! ## The angle information of the whole path -/

section Ang

variable (π : Proc M.N M.Φ (ℕ × ℤ))

theorem mu_A (hI : π.toInput = treeInput M σ) (g : M.Φ) : π.μ g = M.T.μ g := by
  rw [show π.μ = (treeInput M σ).μ from congrArg Input.μ hI]
  rfl

/-- The stopping level is determined by the slope cell at its own depth. -/
theorem stop_congr {g g' : M.Φ} (h : M.T.key (M.stop g) g' = M.T.key (M.stop g) g) :
    M.stop g' = M.stop g := by
  have hτ : ∀ i ≤ M.stop g, (i < M.stop g' ↔ i < M.stop g) :=
    fun i hi => M.isStop i g g' (M.T.key_eq_of_le hi h)
  apply le_antisymm
  · by_contra h1
    exact lt_irrefl _ ((hτ _ le_rfl).1 (not_le.1 h1))
  · by_contra h1
    have h2 := not_le.1 h1
    exact lt_irrefl _ ((hτ _ h2.le).2 h2)

/-- After `n` segments with `b_n` beyond the last major position, the end cell is `E` (depth `τ`). -/
theorem cF_end {n : ℕ} {g : M.Φ} (hn : (pth M σ g).nM < bM σ.o σ.K n) :
    cF M σ n g = (M.stop g, M.T.key (M.stop g) g) := by
  simp only [cF, dpt_eq_stop hn]

theorem cF_end_eq_iff {n : ℕ} (hn : ∀ g, (pth M σ g).nM < bM σ.o σ.K n) (g g' : M.Φ) :
    cF M σ n g' = cF M σ n g ↔ M.T.key (M.stop g) g' = M.T.key (M.stop g) g := by
  rw [cF_end (hn g), cF_end (hn g')]
  constructor
  · intro h
    have h1 : M.stop g' = M.stop g := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h2
    rw [h1] at h2
    exact h2
  · intro h
    rw [stop_congr h, h]

/-- **The angle information along the whole path** (`∑ a_l` of §6.1, `Rectangles.SegModel.aSum`) is the
information `∑_{i < τ} J_i` of the stopping cell `E` of the tree model, once `b_n` lies beyond the last
major position of every path. -/
theorem aSum_A (hI : π.toInput = treeInput M σ) {n : ℕ} (hn : ∀ g, (pth M σ g).nM < bM σ.o σ.K n)
    (g : M.Φ) : π.model.aSum n g = ∑ i ∈ range (M.stop g), M.T.J i g := by
  have hμ := mu_A π hI
  have hc := cell_A π hI
  have hpos : 0 < π.model.μ g := by rw [π.model_μ, hμ]; exact M.T.μ_pos g
  rw [Rectangles.SegModel.aSum_eq _ n hpos]
  have ham : π.model.angF.am n g = M.T.cm (M.stop g) g := by
    unfold Rectangles.Filt.am Rectangles.atomMass Rectangles.massOf
    unfold FlagTree.cm FlagTree.cmP FlagTree.mass FlagTree.cellP
    refine Finset.sum_congr ?_ (fun g' _ => hμ g')
    ext g'
    simp only [mem_filter, mem_univ, true_and, FlagTree.triv]
    show π.cell n (π.S g') = π.cell n (π.S g) ↔ M.T.key (M.stop g) g' = M.T.key (M.stop g) g
    rw [hc, hc]
    exact cF_end_eq_iff hn g g'
  rw [ham]
  have h1 := M.T.sum_infoP FlagTree.triv (M.stop g) g
  rw [show M.T.cmP FlagTree.triv 0 g = 1 from M.T.cm_zero g, Real.logb_one, zero_sub] at h1
  exact h1.symm

/-- `Θ = a₀ log₂ m ≤ ∑ a_l` on every path (the stopping cell has mass at most `m^{-a₀}`;
hypothesis `hC43a` of `Packing.HypEq6_2` with `a₀ = (1 + d)/2`, `L = log₂ m`). -/
theorem Theta_le_aSum_A (hI : π.toInput = treeInput M σ) {n : ℕ}
    (hn : ∀ g, (pth M σ g).nM < bM σ.o σ.K n) (g : M.Φ) : M.Θ ≤ π.model.aSum n g := by
  rw [aSum_A π hI hn g]
  have h1 := M.T.sum_infoP FlagTree.triv (M.stop g) g
  rw [show M.T.cmP FlagTree.triv 0 g = 1 from M.T.cm_zero g, Real.logb_one, zero_sub] at h1
  have hcm : M.T.cm (M.stop g) g ≤ (2 : ℝ) ^ (-M.Θ) := by
    rw [← M.thr_eq]
    have e : M.T.cm (M.stop g) g =
        ((M.C.realTree.node (M.stop g) g).card : ℝ) / Fintype.card M.Φ :=
      cmP_triv_eq M.C (M.stop g) g
    rw [e, div_le_iff₀ M.card_pos]
    exact M.C.stopD_spec M.hτ g
  have hpos := M.T.cmP_pos FlagTree.triv (M.stop g) g
  have h2 := Real.logb_le_logb_of_le one_lt_two hpos hcm
  rw [Real.logb_rpow two_pos (by norm_num)] at h2
  show M.Θ ≤ ∑ i ∈ range (M.stop g), M.T.infoP FlagTree.triv i g
  rw [h1]
  linarith

/-- The expectation of `∑ a_l` (`Packing.EaSum π n`, written out) is `E[∑_{i<τ} J_i] = H(E)` of the tree model
(Corollary 4.3 in `SlopeTree.treeModels_exist` bounds it by `Θ + η log₂ m`: hypothesis `hC43b`). -/
theorem EaSum_A (hI : π.toInput = treeInput M σ) {n : ℕ} (hn : ∀ g, (pth M σ g).nM < bM σ.o σ.K n) :
    ∑ g, π.μ g * π.model.aSum n g = M.T.E (fun f => ∑ i ∈ range (M.stop f), M.T.J i f) := by
  unfold FlagTree.E
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [aSum_A π hI hn g, mu_A π hI g]

end Ang

end TreeInput
end Halving
