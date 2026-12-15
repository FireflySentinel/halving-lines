import Halving.Process
import Halving.Segments
import Halving.Covariance
import Halving.MutualInfo
import Halving.Likelihood
import Halving.Prop3_1.CoverAbstract

/-!
# Proposition 6.2: definitions (§3.2, §3.3, Lemma 3.3 and the proof of Proposition 6.2 on the process of §6.1)

Everything is defined over a process `π : Process.Proc N Φ C` (§6.1)
and a flag tree `T` (`Segments.FlagTree`, from the tree model), linked by `Link` (dyadic angle cells, same flag weights,
slope keys).

* Segment-local objects of segment `l+1` of a flag `g` (`l` segments done):
  `sig` (the law `σ` of the flag given the history after `l` segments), the normalised
  coordinates `sN`, `xN`, `yN` of §3 (normalised as in the proof of Proposition 6.2: the start angle cell and the root rectangle of the
  segment become `[0,1)`), the relative depth `nE` of the end cell, `fseq` (`f_i(j)` of §3.3),
  the labels of (3.7) (`lU`, `lA`, `lV`, `lY`, `lG`, `kl_eq3_7`), the angle-separation exception
  `SepE`, the ratio exception `RatE` of Lemma 3.4 (ii), the boundary exceptions `IntE`, and `Exc_eq3_13`.
* The horizontal weight `hw` (`u_j` on the ancestors of a regular leaf), the second flag law
  `comp` (proof of Proposition 6.2), and the exclusions `NearMid` (the first), `PxBig` (the second),
  `BeBig` (the third, (6.6)) and `WSmall` (the end-of-segment bound) of the proof of Proposition 6.2.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace HorizInfo

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-! ## Link between the process and the flag tree -/

/-- The process `π` and the flag tree `T` describe the same flags: same weights, the keys of `T`
are the dyadic digits of the normalised slope `(S - θs)/2`, and every angle cell `c` is the dyadic
interval of depth `dep c` and index `ky c` of the root `[θs, θs + 2)`; end cells get deeper. -/
structure Link (π : Proc N Φ C) (T : Segments.FlagTree Φ) (θs : ℝ) (dep : C → ℕ) (ky : C → ℤ) :
    Prop where
  μ_eq : ∀ g, π.μ g = T.μ g
  key_eq : ∀ i g, T.key i g = ⌊(π.S g - θs) / 2 * 2 ^ i⌋
  sc_eq : ∀ c, π.sc c = θs + 2 * (ky c : ℝ) / 2 ^ dep c
  wc_eq : ∀ c, π.wc c = 2 / 2 ^ dep c
  dep_le : ∀ l g, dep (π.cell l (π.S g)) ≤ dep (π.cell (l + 1) (π.S g))

/-! ## Segment-local objects -/

section Local

variable (π : Proc N Φ C) (l : ℕ) (g : Φ)

/-- Mass of the history atom of `g` after `l` segments. -/
def hm : ℝ := ∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g), π.μ g'

/-- **`σ`**: the law of the flag given the history after `l` segments (§3, proof of Proposition 6.2). -/
def sig (g' : Φ) : ℝ := if π.hist l g' = π.hist l g then π.μ g' / hm π l g else 0

/-- The start angle cell of segment `l+1`. -/
def c0 : C := (π.hist l g).1

/-- Absolute depth of the start angle cell. -/
def d0 (dep : C → ℕ) : ℕ := dep (c0 π l g)

/-- Relative depth `n` of the end cell of segment `l+1` of `g`. -/
def nE (dep : C → ℕ) : ℕ := dep (π.cOf l g) - dep (c0 π l g)

/-- Normalised slope: the start cell becomes `[0,1)`. -/
def sN (g' : Φ) : ℝ := (π.S g' - π.sc (c0 π l g)) / π.wc (c0 π l g)

/-- Normalised abscissa: the root rectangle of the segment becomes `[0,1)` (§3, unit `2ρ`). -/
def xN (g' : Φ) : ℝ := (π.x (π.P g') - π.rootX l (π.hist l g)) / rootW (π.hist l g)

/-- Normalised ordinate, sheared by the start slope (unit `2ρ` times the start width). -/
def yN (g' : Φ) : ℝ :=
  (π.y (π.P g') - π.sc (c0 π l g) * π.x (π.P g')) / (π.wc (c0 π l g) * rootW (π.hist l g))

/-- `W_j = y - s (x - x_j)` in the normalised coordinates. -/
def Wv (j : ℕ) : Φ → ℝ := Covariance.Wfun (sN π l g) (xN π l g) (yN π l g) j

/-- `Z_i = y - s_i x` in the normalised coordinates. -/
def Zv (i : ℕ) : Φ → ℝ := Covariance.Zfun (sN π l g) (xN π l g) (yN π l g) i

/-- **`f_i(j)` of §3.3** for the `W_j`-grid shift `θWj`. -/
def fseq (θWj : ℝ) (c j : ℕ) (i : ℕ) : ℝ :=
  Covariance.fval (sig π l g) (sN π l g) (xN π l g) (yN π l g) θWj c j i g

/-- A dyadic cell index as a natural number (`0` outside `[0,1)`), for `MutualInfo`. -/
def ccell (j : ℕ) (t : ℝ) : ℕ := if 0 ≤ t ∧ t < 1 then (Covariance.dcell j t).toNat else 0

/-- The horizontal cell `X_j` (`MutualInfo` form). -/
def Xn (j : ℕ) (g' : Φ) : ℕ := ccell j (xN π l g g')

/-- The angle cell `S_i` (`MutualInfo` form). -/
def Sn (i : ℕ) (g' : Φ) : ℕ := ccell i (sN π l g g')

/-- The cell of width `2^k` of the grid shifted by `t`. -/
def gc (t : ℝ) (k : ℤ) (v : ℝ) : ℤ := Covariance.gcell t ((2 : ℝ) ^ k) v

/-! ### The labels of (3.7) (`MutualInfo.lemma3_3_count`) -/

/-- `U j i = (X_j, S_i, W_j-cell of width 2^{B-i-j})`. -/
def lU (θW : ℕ → ℝ) (B : ℕ) (j i : ℕ) (g' : Φ) : ℕ × ℕ × ℤ :=
  (Xn π l g j g', Sn π l g i g', gc (θW j) ((B : ℤ) - i - j) (Wv π l g j g'))

/-- `A j i = (S_{i+r}, W_j-cell of width 2^{-i-j-r})`. -/
def lA (θW : ℕ → ℝ) (r : ℕ) (j i : ℕ) (g' : Φ) : ℕ × ℤ :=
  (Sn π l g (i + r) g', gc (θW j) (-((i + j + r : ℕ) : ℤ)) (Wv π l g j g'))

/-- `V i j = (S_i, X_j, Z_i-cell of width 2^{B-i-j})`. -/
def lV (θZ : ℕ → ℝ) (B : ℕ) (i j : ℕ) (g' : Φ) : ℕ × ℕ × ℤ :=
  (Sn π l g i g', Xn π l g j g', gc (θZ i) ((B : ℤ) - i - j) (Zv π l g i g'))

/-- `Y i j = (X_{j+r}, Z_i-cell of width 2^{-i-j-r})`. -/
def lY (θZ : ℕ → ℝ) (r : ℕ) (i j : ℕ) (g' : Φ) : ℕ × ℤ :=
  (Xn π l g (j + r) g', gc (θZ i) (-((i + j + r : ℕ) : ℤ)) (Zv π l g i g'))

/-- `G i j = (S_i, X_j, H, X_{j+r})`. -/
def lG (θW : ℕ → ℝ) (B r : ℕ) (i j : ℕ) (g' : Φ) : ℕ × ℕ × ℤ × ℕ :=
  (Sn π l g i g', Xn π l g j g', gc (θW j) ((B : ℤ) - i - j) (Wv π l g j g'),
    Xn π l g (j + r) g')

/-- **The two terms of (3.7)** at the flag `ω`, with `B_ν` the fine horizontal cell `X_{j+r}` of
`ω` and `H`, `T` its coarse cells (Lemma 3.3). -/
def kl_eq3_7 (θW θZ : ℕ → ℝ) (B r i j : ℕ) (ω : Φ) : ℝ :=
  MutualInfo.klCond (sig π l g) (lA π l g θW r j i) (Xn π l g (j + r)) (lU π l g θW B j i) ω +
    MutualInfo.condExp (sig π l g) (lG π l g θW B r i j) (fun ω' =>
      if lV π l g θZ B i j ω' = lV π l g θZ B i j ω then
        MutualInfo.klCond (sig π l g) (Sn π l g (i + r)) (lY π l g θZ r i j) (lV π l g θZ B i j) ω'
      else 0) ω

/-! ### The exceptions of §3.3 -/

/-- The point and the angle cell `S_i`. -/
def gPS (i : ℕ) (g' : Φ) : Fin N × ℕ := (π.P g', Sn π l g i g')

/-- The candidate fine cells of a good position `i`: the cells of depth `i + 1 + r₀` inside
`S_i`, by their relative index. -/
def cand (r0 i : ℕ) (m : Fin (2 ^ (r0 + 1))) (g' : Φ) : Prop :=
  Sn π l g (i + 1 + r0) g' = 2 ^ (r0 + 1) * Sn π l g i g' + (m : ℕ)

/-- Angle separation exception at position `i` (Lemma 3.4 (i)), along the point
partition `(S_i, X_j, T_j)`, `j ≤ Nj`. -/
def SepE (θZ : ℕ → ℝ) (B r0 Nj i : ℕ) (α ω₀ : ℝ) (ω : Φ) : Prop :=
  Likelihood.SepExc (sig π l g) (lV π l g θZ B i) (gPS π l g i) Nj (2 ^ (r0 + 1))
    (cand π l g r0 i) α ω₀ ω

/-- `G_j` of (3.12) for the pair `(k, i)`: `(S_k, X_j, Z_k-cell of width 2^{B+c/2-i-j})`. -/
def lR (θZ : ℕ → ℝ) (B c k i : ℕ) (j : ℕ) (g' : Φ) : ℕ × ℕ × ℤ :=
  (Sn π l g k g', Xn π l g j g', gc (θZ k) ((B : ℤ) + (c / 2 : ℕ) - i - j) (Zv π l g k g'))

/-- The ratio exception of Lemma 3.4 (ii) for the pair `(k, i)`, `u = 10 log B`. -/
def RatE (θZ : ℕ → ℝ) (B c Nj k i : ℕ) (ω : Φ) : Prop :=
  Likelihood.RatioExc (sig π l g) (Sn π l g i) (lR π l g θZ B c k i) (gPS π l g k) Nj
    (10 * Real.logb 2 B) ω

/-- The boundary exceptions at `(i, j)`: Lemma 3.2's interior conditions for `H`, `T` and the two
boundary conditions behind (3.12) (with `k` the first ordinary position). -/
def IntE (θW θZ : ℕ → ℝ) (ε₀ : ℝ) (B c i j k : ℕ) : Prop :=
  ¬ Covariance.Interior (θW j) (2 ^ ((B : ℤ) - i - j)) ε₀ (Wv π l g j g) ∨
  ¬ Covariance.Interior (θZ i) (2 ^ ((B : ℤ) - i - j)) ε₀ (Zv π l g i g) ∨
  ¬ Covariance.Interior (θZ k) (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2))
      (Zv π l g k g) ∨
  ¬ Covariance.Interior (θW j) (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j)) ((2 ^ (c / 2) + 2) / 2 ^ c)
      (Wv π l g j g)

end Local

/-! ## Positions of the segment (relative depths) -/

section Pos

variable (π : Proc N Φ C) (T : Segments.FlagTree Φ) (dep : C → ℕ) (l : ℕ) (g : Φ)

/-- Relative position `i` of segment `l+1` of `g` is good (Lemma 4.4), at absolute depth `d0 + i`. -/
def goodR (lam0 α γ : ℝ) (r0 : ℕ) (i : ℕ) : Prop :=
  i < nE π l g dep ∧ T.GoodAt π.P lam0 α γ r0 (d0 π l g dep + i) g

/-- Relative position `i` is ordinary (`λ ≤ sb`). -/
def ordR (lam : ℝ) (i : ℕ) : Prop := lam ≤ T.sb (d0 π l g dep + i) g

/-- Some position of `[i-B, i)` is ordinary. -/
def hasOrd (lam : ℝ) (B i : ℕ) : Prop := ∃ k ∈ Ico (i - B) i, ordR π T dep l g lam k

/-- The first ordinary position of `[i-B, i)` (`i` if there is none). -/
def kOf (lam : ℝ) (B i : ℕ) : ℕ :=
  if h : ∃ k, k ∈ Ico (i - B) i ∧ ordR π T dep l g lam k then Nat.find h else i

/-- The actual angle information `a_l` of segment `l+1` of `g` (the third exclusion (6.6) in the proof of Proposition 6.2). -/
def aSeg : ℝ := ∑ p ∈ Ico (d0 π l g dep) (d0 π l g dep + nE π l g dep), T.J p g

/-- **The exceptional positions for (3.13)** at the sample `(g, j, g')` with grid shifts `θW`, `θZ`:
the first `B` positions, (3.7) failing at either end (Lemma 3.3), angle separation (Lemma 3.4 (i)), the
ratio exception of Lemma 3.4 (ii) at the first ordinary position, and the boundary exceptions. -/
def Exc_eq3_13 (θW θZ : ℕ → ℝ) (lam χ α ω₀ ε₀ : ℝ) (B c r r0 Nj j : ℕ) (g' : Φ) (i : ℕ) : Prop :=
  i < B ∨ χ < kl_eq3_7 π l g θW θZ B r i j g ∨ χ < kl_eq3_7 π l g θW θZ B r i j g' ∨
    SepE π l g θZ B r0 Nj i α ω₀ g ∨
    (hasOrd π T dep l g lam B i ∧ RatE π l g θZ B c Nj (kOf π T dep l g lam B i) i g) ∨
    IntE π l g θW θZ ε₀ B c i j (kOf π T dep l g lam B i)

end Pos

/-! ## The horizontal weight and the second flag (proof of Proposition 6.2) -/

section Weight

variable (π : Proc N Φ C)

/-- The depth-`j` cell `Q_j` (both indices) of the point of `g'` in the tree of segment `l+1`
of `g`. -/
def Qc (l : ℕ) (g : Φ) (j : ℕ) (g' : Φ) : ℤ × ℤ :=
  π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g')

/-- `σ_e` on flags: the law of the flag given the atom (history, end cell, strip, selection). -/
def sigE (l : ℕ) (g : Φ) (g' : Φ) : ℝ :=
  if g' ∈ π.atom l g then π.μ g' / ∑ x ∈ π.atom l g, π.μ x else 0

/-- The flags of the atom in `Q_j(P)` and in the same horizontal child `X_{j+1}(P)`. -/
def sameV (l : ℕ) (g : Φ) (j : ℕ) : Finset Φ :=
  (π.atom l g).filter fun g' => Qc π l g j g' = Qc π l g j g ∧
    (Qc π l g (j + 1) g').1 = (Qc π l g (j + 1) g).1

/-- The flags of the atom in `Q_j(P)` but in the other horizontal child. -/
def other (l : ℕ) (g : Φ) (j : ℕ) : Finset Φ :=
  (π.atom l g).filter fun g' => Qc π l g j g' = Qc π l g j g ∧
    (Qc π l g (j + 1) g').1 ≠ (Qc π l g (j + 1) g).1

/-- **The second flag** (proof of Proposition 6.2): drawn from `σ_e` in the other horizontal child of `Q_j(P)`. -/
def comp (l : ℕ) (g : Φ) (j : ℕ) (g' : Φ) : ℝ :=
  if g' ∈ other π l g j then π.μ g' / ∑ x ∈ other π l g j, π.μ x else 0

variable {π}

/-- **The horizontal weight** (proof of Proposition 6.2, without the flag and choice probabilities): `u_j` of (5.5) on
the ancestors of a regular leaf. -/
def hw (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : ℝ :=
  if Proc.Regular hH l g ∧ j < Proc.leafDepth hH l g then Proc.uInfo hH l g j else 0

/-- `p_x = σ_e(X_{j+1}(P) | Q_j(P))` of (5.5), so that `u_j = -log₂ p_x`. -/
def px (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : ℝ :=
  (∑ q ∈ univ.filter (fun q => (Proc.treeOf hH l g).cell j q =
      (Proc.treeOf hH l g).cell j (Proc.ptOf hH l g) ∧ ((Proc.treeOf hH l g).cell (j + 1) q).1 =
        ((Proc.treeOf hH l g).cell (j + 1) (Proc.ptOf hH l g)).1), (Proc.treeOf hH l g).σ q) /
    (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g)

variable (π)

/-! ### The exclusions in the proof of Proposition 6.2 -/

/-- The first exclusion: `P` within `κ_x` times the width of `X_j` of the line between its two children. -/
def NearMid (κx : ℝ) (l : ℕ) (g : Φ) (j : ℕ) : Prop :=
  |xN π l g g - (Covariance.dleft j (xN π l g g) + 1 / 2 ^ (j + 1))| < κx / 2 ^ j

variable {π}

/-- The second exclusion: `p_x > 1 - λ_x`. -/
def PxBig (hH : π.Hyp) (lamx : ℝ) (l : ℕ) (g : Φ) (j : ℕ) : Prop := 1 - lamx < px hH l g j

variable (π)

/-- The `σ`-mass of the label `e` (end cell, strip, selection) of `g`. -/
def sigEl (l : ℕ) (g : Φ) : ℝ :=
  ∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
    π.vOf l g' = π.vOf l g ∧ (π.selected l g' ↔ π.selected l g)), sig π l g g'

/-- The third exclusion ((6.6)): the information `b_e` of the label exceeds `a_l + ε₁ K`. -/
def BeBig (T : Segments.FlagTree Φ) (dep : C → ℕ) (ε₁ K : ℝ) (l : ℕ) (g : Φ) : Prop :=
  sigEl π l g < (2 : ℝ) ^ (-(aSeg π T dep l g + ε₁ * K))

/-- The end-of-segment bound (proof of Proposition 6.2, counterpart of (6.7)): in the
horizontal child `V` of `Q_j(P)`, the `W_j`-cell of width `2^{c-n-j}` of `P`
has conditional probability below `2^{-ε₁ K}`. -/
def WSmall (dep : C → ℕ) (θWj : ℝ) (c : ℕ) (ε₁ K : ℝ) (l : ℕ) (g : Φ) (j : ℕ) : Prop :=
  ∑ g' ∈ (sameV π l g j).filter (fun g' =>
      gc θWj ((c : ℤ) - nE π l g dep - j) (Wv π l g j g') =
        gc θWj ((c : ℤ) - nE π l g dep - j) (Wv π l g j g)), π.μ g' <
    (2 : ℝ) ^ (-(ε₁ * K)) * ∑ g' ∈ sameV π l g j, π.μ g'

end Weight

end HorizInfo
end Halving
