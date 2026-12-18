module

public import Halving.Process
public import Halving.Segments.Base
public import Halving.Segments.Lemma4_4
public import Halving.Segments.Path
public import Halving.Segments.Descendants
public import Halving.Segments.Selection
public import Halving.Segments.SegProps
public import Halving.Covariance
public import Halving.MutualInfo.Info
public import Halving.MutualInfo.Numeric
public import Halving.MutualInfo.Tree
public import Halving.MutualInfo.Weights
public import Halving.MutualInfo.Lemma3_3
public import Halving.Likelihood
public import Halving.Prop3_1.CoverAbstract

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace HorizInfo

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

structure Link (π : Proc N Φ C) (T : Segments.FlagTree Φ) (θs : ℝ) (dep : C → ℕ) (ky : C → ℤ) :
    Prop where
  μ_eq : ∀ g, π.μ g = T.μ g
  key_eq : ∀ i g, T.key i g = ⌊(π.S g - θs) / 2 * 2 ^ i⌋
  sc_eq : ∀ c, π.sc c = θs + 2 * (ky c : ℝ) / 2 ^ dep c
  wc_eq : ∀ c, π.wc c = 2 / 2 ^ dep c
  dep_le : ∀ l g, dep (π.cell l (π.S g)) ≤ dep (π.cell (l + 1) (π.S g))

section Local

variable (π : Proc N Φ C) (l : ℕ) (g : Φ)

def hm : ℝ := ∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g), π.μ g'

def sig (g' : Φ) : ℝ := if π.hist l g' = π.hist l g then π.μ g' / hm π l g else 0

def c0 : C := (π.hist l g).1

def d0 (dep : C → ℕ) : ℕ := dep (c0 π l g)
def nE (dep : C → ℕ) : ℕ := dep (π.cOf l g) - dep (c0 π l g)

def sN (g' : Φ) : ℝ := (π.S g' - π.sc (c0 π l g)) / π.wc (c0 π l g)
def xN (g' : Φ) : ℝ := (π.x (π.P g') - π.rootX l (π.hist l g)) / rootW (π.hist l g)
def yN (g' : Φ) : ℝ :=
  (π.y (π.P g') - π.sc (c0 π l g) * π.x (π.P g')) / (π.wc (c0 π l g) * rootW (π.hist l g))

def ccell (j : ℕ) (t : ℝ) : ℕ := if 0 ≤ t ∧ t < 1 then (Covariance.dcell j t).toNat else 0

def Xn (j : ℕ) (g' : Φ) : ℕ := ccell j (xN π l g g')

end Local

section Pos

variable (π : Proc N Φ C) (T : Segments.FlagTree Φ) (dep : C → ℕ) (l : ℕ) (g : Φ)
def aSeg : ℝ := ∑ p ∈ Ico (d0 π l g dep) (d0 π l g dep + nE π l g dep), T.J p g

end Pos

section Weight

variable (π : Proc N Φ C)

def Qc (l : ℕ) (g : Φ) (j : ℕ) (g' : Φ) : ℤ × ℤ :=
  π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g')

def sameV (l : ℕ) (g : Φ) (j : ℕ) : Finset Φ :=
  (π.atom l g).filter fun g' => Qc π l g j g' = Qc π l g j g ∧
    (Qc π l g (j + 1) g').1 = (Qc π l g (j + 1) g).1

def other (l : ℕ) (g : Φ) (j : ℕ) : Finset Φ :=
  (π.atom l g).filter fun g' => Qc π l g j g' = Qc π l g j g ∧
    (Qc π l g (j + 1) g').1 ≠ (Qc π l g (j + 1) g).1

variable {π}

def hw (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : ℝ :=
  if Proc.Regular hH l g ∧ j < Proc.leafDepth hH l g then Proc.uInfo hH l g j else 0

def px (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : ℝ :=
  (∑ q ∈ univ.filter (fun q => (Proc.treeOf hH l g).cell j q =
      (Proc.treeOf hH l g).cell j (Proc.ptOf hH l g) ∧ ((Proc.treeOf hH l g).cell (j + 1) q).1 =
        ((Proc.treeOf hH l g).cell (j + 1) (Proc.ptOf hH l g)).1), (Proc.treeOf hH l g).σ q) /
    (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g)

variable (π)

def NearMid (κx : ℝ) (l : ℕ) (g : Φ) (j : ℕ) : Prop :=
  |xN π l g g - (Covariance.dleft j (xN π l g g) + 1 / 2 ^ (j + 1))| < κx / 2 ^ j
variable {π}

variable (π)

def sigEl (l : ℕ) (g : Φ) : ℝ :=
  ∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
    π.vOf l g' = π.vOf l g ∧ (π.selected l g' ↔ π.selected l g)), sig π l g g'

def BeBig (T : Segments.FlagTree Φ) (dep : C → ℕ) (ε₁ K : ℝ) (l : ℕ) (g : Φ) : Prop :=
  sigEl π l g < (2 : ℝ) ^ (-(aSeg π T dep l g + ε₁ * K))

end Weight

end HorizInfo
end Halving
