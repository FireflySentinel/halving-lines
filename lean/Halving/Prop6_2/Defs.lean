module

public import Halving.Process
public import Halving.Segments
public import Halving.Covariance
public import Halving.MutualInfo
public import Halving.Likelihood
public import Halving.Prop3_1.CoverAbstract

/-!
# Proposition 6.2: definitions (§3.2, §3.3, Lemma 3.3 and the proof of Proposition 6.2 on the process of §6.1)

Everything is defined over a process `π : Process.Proc N Φ C` (§6.1)
and a flag tree `T` (`Segments.FlagTree`, from the tree model), linked by `Link` (dyadic angle cells, same flag weights,
slope keys).

* Segment-local objects of segment `l+1` of a flag `g` (`l` segments done):
  `sig` (the law `σ` of the flag given the history after `l` segments), the normalised
  coordinates `sN`, `xN`, `yN` of §3 (normalised as in the proof of Proposition 6.2: the start angle cell and the root rectangle of the
  segment become `[0,1)`), the relative depth `nE` of the end cell, `fseq` (`f_i(j)` of §3.3),
  the labels of (3.7) (`lU`, `lA`, `lV`, `lY`, `lG`, `kl_eq3_7`), and the angle information `aSeg`.
* The horizontal weight `hw` (`u_j` on the ancestors of a regular leaf), the second flag law
  `comp` (proof of Proposition 6.2), and the exclusions `NearMid` (the first), `PxBig` (the second),
  `BeBig` (the third, (6.6)) and `WSmall` (the end-of-segment bound) of the proof of Proposition 6.2.
-/

@[expose] public section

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

/-- A dyadic cell index as a natural number (`0` outside `[0,1)`), for `MutualInfo`. -/
def ccell (j : ℕ) (t : ℝ) : ℕ := if 0 ≤ t ∧ t < 1 then (Covariance.dcell j t).toNat else 0

/-- The horizontal cell `X_j` (`MutualInfo` form). -/
def Xn (j : ℕ) (g' : Φ) : ℕ := ccell j (xN π l g g')

end Local

/-! ## The angle information of the segment -/

section Pos

variable (π : Proc N Φ C) (T : Segments.FlagTree Φ) (dep : C → ℕ) (l : ℕ) (g : Φ)

/-- The actual angle information `a_l` of segment `l+1` of `g` (the third exclusion (6.6) in the proof of Proposition 6.2). -/
def aSeg : ℝ := ∑ p ∈ Ico (d0 π l g dep) (d0 π l g dep + nE π l g dep), T.J p g

end Pos

/-! ## The horizontal weight and the second flag (proof of Proposition 6.2) -/

section Weight

variable (π : Proc N Φ C)

/-- The depth-`j` cell `Q_j` (both indices) of the point of `g'` in the tree of segment `l+1`
of `g`. -/
def Qc (l : ℕ) (g : Φ) (j : ℕ) (g' : Φ) : ℤ × ℤ :=
  π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g')

/-- The flags of the atom in `Q_j(P)` and in the same horizontal child `X_{j+1}(P)`. -/
def sameV (l : ℕ) (g : Φ) (j : ℕ) : Finset Φ :=
  (π.atom l g).filter fun g' => Qc π l g j g' = Qc π l g j g ∧
    (Qc π l g (j + 1) g').1 = (Qc π l g (j + 1) g).1

/-- The flags of the atom in `Q_j(P)` but in the other horizontal child. -/
def other (l : ℕ) (g : Φ) (j : ℕ) : Finset Φ :=
  (π.atom l g).filter fun g' => Qc π l g j g' = Qc π l g j g ∧
    (Qc π l g (j + 1) g').1 ≠ (Qc π l g (j + 1) g).1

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

variable (π)

/-- The `σ`-mass of the label `e` (end cell, strip, selection) of `g`. -/
def sigEl (l : ℕ) (g : Φ) : ℝ :=
  ∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
    π.vOf l g' = π.vOf l g ∧ (π.selected l g' ↔ π.selected l g)), sig π l g g'

/-- The third exclusion ((6.6)): the information `b_e` of the label exceeds `a_l + ε₁ K`. -/
def BeBig (T : Segments.FlagTree Φ) (dep : C → ℕ) (ε₁ K : ℝ) (l : ℕ) (g : Φ) : Prop :=
  sigEl π l g < (2 : ℝ) ^ (-(aSeg π T dep l g + ε₁ * K))

end Weight

end HorizInfo
end Halving
