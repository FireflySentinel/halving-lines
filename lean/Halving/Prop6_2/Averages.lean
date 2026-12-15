import Halving.Prop6_2.Defs

/-!
# Proposition 6.2: the averages over the random choices, and the global sums

* `upd π l h a`: the process with the random choice of segment `l+1` at the history `h` replaced
  by `a` (horizontal shift, vertical shift, scale index); `qa` its law (uniform shifts, the scale
  law of §6.1).
* `Avg pθ π Lmax`: the random choices form a finite probability space `Θ` (weights `pθ`), all
  processes `π θ` share the input and the parameters, and the choice of segment `l+1` at the
  history of a flag can be resampled independently (product structure).
* Global sums over `(θ, g, l, j)` weighted by `pθ θ · μ g · hw` (`Hsum` = ℋ of §6.1), the
  expected total scale `EDsel` and number `ENsel` of selected segments, the vertical information
  `vInfo`, `Ev` (the `E v` of (6.3)).
* The grid shifts of §3.2 for `W_j` and `Z_i`: `Zeta`, uniform, `θWz`, `θZz`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace HorizInfo

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-! ## Resampling the random choice of one segment -/

/-- The process with the random choice of segment `l+1` at the history `h` replaced by `a`. -/
def upd (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N))
    (a : Fin (2 ^ π.J) × Fin (2 ^ π.J) × Fin π.nR) : Proc N Φ C :=
  { π with θ := fun l' h' => if l' = l ∧ h' = h then a else π.θ l' h' }

/-- The law of one random choice: uniform shifts, the scale index with the law of §6.1. -/
def qa (π : Proc N Φ C) (a : Fin (2 ^ π.J) × Fin (2 ^ π.J) × Fin π.nR) : ℝ :=
  1 / ((2 : ℝ) ^ π.J) ^ 2 * Rectangles.prD π.δK π.nR (a.2.2 : ℕ)

/-- The process with the scale of segment ¤l+1¤ replaced by ¤s¤ (at every history; the shifts
are kept). -/
def updS (π : Proc N Φ C) (l : ℕ) (s : Fin π.nR) : Proc N Φ C :=
  { π with θ := fun l' h => ((π.θ l' h).1, (π.θ l' h).2.1, if l' = l then s else (π.θ l' h).2.2) }

/-- Two processes agree on the first ¤l¤ segments and on the shifts of segment ¤l+1¤: same input
and parameters, the same records after ¤l¤ segments, the same shifts of segment ¤l+1¤ (as
numbers). -/
structure SameShift (l : ℕ) (π₁ π₂ : Proc N Φ C) : Prop where
  input : π₁.toInput = π₂.toInput
  params : π₁.toParams = π₂.toParams
  recs : π₁.RecF l = π₂.RecF l
  shx : ∀ h, ((π₁.θ l h).1 : ℕ) = ((π₂.θ l h).1 : ℕ)
  shy : ∀ h, ((π₁.θ l h).2.1 : ℕ) = ((π₂.θ l h).2.1 : ℕ)

/-- Two processes agree up to and including the random choice of segment ¤l+1¤. -/
structure SameUpTo (l : ℕ) (π₁ π₂ : Proc N Φ C) : Prop extends SameShift l π₁ π₂ where
  sc : ∀ h, ((π₁.θ l h).2.2 : ℕ) = ((π₂.θ l h).2.2 : ℕ)

/-- ¤G¤ depends only on the first ¤l+1¤ segments. -/
def SegInv (l : ℕ) (G : Proc N Φ C → ℝ) : Prop := ∀ π₁ π₂, SameUpTo l π₁ π₂ → G π₁ = G π₂

/-- The random choices: a finite probability space, all
processes with the same input and parameters, and, for ¤l < Lmax¤, the scale of segment ¤l+1¤ has
the law of §6.1 independently of everything before it: for every quantity ¤G¤ depending only on the
first ¤l+1¤ segments, averaging over the choices equals averaging over the choices with the scale
of segment ¤l+1¤ resampled (¤updS¤).  (For ¤Θ = Fin Lmax → Fin R¤ with the product of the laws of §6.1 and
shifts of segment ¤l+1¤ depending on the choices before ¤l+1¤ only.) -/
structure Avg {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (Lmax : ℕ) : Prop where
  nonneg : ∀ θ, 0 ≤ pθ θ
  total : ∑ θ, pθ θ = 1
  input : ∀ θ θ', (π θ).toInput = (π θ').toInput
  params : ∀ θ θ', (π θ).toParams = (π θ').toParams
  resample : ∀ l < Lmax, ∀ G : Proc N Φ C → ℝ, SegInv l G →
    ∑ θ, pθ θ * G (π θ) =
      ∑ θ, pθ θ * ∑ s : Fin (π θ).nR, Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) * G (updS (π θ) l s)

/-! ## Global sums -/

section Sums

variable {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (hH : ∀ θ, (π θ).Hyp)

/-- **ℋ of §6.1**: the total horizontal weight. -/
def Hsum (Lmax Jmax : ℕ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, ∑ j ∈ range Jmax, hw (hH θ) l g j

/-- The horizontal weight of the samples `(θ, l, g, j)` in `D`. -/
def Hbad (Lmax Jmax : ℕ) (D : Θ → ℕ → Φ → ℕ → Prop) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, ∑ j ∈ range Jmax,
    if D θ l g j then hw (hH θ) l g j else 0

/-- Expected total scale `D` of the selected segments. -/
def EDsel (Lmax : ℕ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax,
    if (π θ).selected l g then (π θ).Dsc l g else 0

/-- Expected number of selected segments. -/
def ENsel (Lmax : ℕ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, if (π θ).selected l g then (1 : ℝ) else 0

end Sums

/-- The vertical information `v_l` of segment `l+1` (§6.1): `-log₂ σ(strip | history, end cell)`. -/
def vInfo (π : Proc N Φ C) (l : ℕ) (g : Φ) : ℝ :=
  -Real.logb 2
    ((∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
        π.vOf l g' = π.vOf l g), π.μ g') /
      ∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g), π.μ g')

/-- **`E v` of (6.3)**. -/
def Ev {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (Lmax : ℕ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, vInfo (π θ) l g

/-! ## The grid shifts of §3.2 -/

/-- The grid shifts: for `j < Jmax` the `W_j`-grid and for `i < Imax` the `Z_i`-grid, each a
multiple of `2^{-q}` in `[0, 2^p)`. -/
abbrev Zeta (Jmax Imax q p : ℕ) := (Fin Jmax → Fin (2 ^ (q + p))) × (Fin Imax → Fin (2 ^ (q + p)))

/-- The `W_j`-grid shift. -/
def θWz {Jmax Imax q p : ℕ} (ζ : Zeta Jmax Imax q p) (j : ℕ) : ℝ :=
  if h : j < Jmax then ((ζ.1 ⟨j, h⟩ : ℕ) : ℝ) / 2 ^ q else 0

/-- The `Z_i`-grid shift. -/
def θZz {Jmax Imax q p : ℕ} (ζ : Zeta Jmax Imax q p) (i : ℕ) : ℝ :=
  if h : i < Imax then ((ζ.2 ⟨i, h⟩ : ℕ) : ℝ) / 2 ^ q else 0

/-- The uniform law of the grid shifts. -/
def pζ (Jmax Imax q p : ℕ) : ℝ := 1 / ((2 : ℝ) ^ (q + p)) ^ (Jmax + Imax)


/-! ## Main positions, the full sample, the segments of the tree model -/

/-- Relative position `i` of segment `l+1` of `g` is a main angle position (smaller branch at
least `λ₀`) before the end of the segment. -/
def mainR (π : Proc N Φ C) (T : Segments.FlagTree Φ) (dep : C → ℕ) (lam0 : ℝ) (l : ℕ) (g : Φ)
    (i : ℕ) : Prop :=
  i < nE π l g dep ∧ lam0 ≤ T.sb (d0 π l g dep + i) g

section Sums2

variable {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (hH : ∀ θ, (π θ).Hyp)

/-- The weight of the full samples `(θ, g, l, j, g', ζ)` against `F`: choice probability, flag
probability, horizontal weight, second flag law (proof of Proposition 6.2) and the uniform grid shifts. -/
def Hbad2 (Lmax Jmax : ℕ) {Z : Type} [Fintype Z] (pz : ℝ) (F : Θ → ℕ → Φ → ℕ → Φ → Z → ℝ) : ℝ :=
  ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, ∑ j ∈ range Jmax, hw (hH θ) l g j *
    ∑ g', comp (π θ) l g j g' * ∑ ζ, pz * F θ l g j g' ζ

end Sums2

/-- The unit at which segment `l` of the tree model starts: `b_0 = 0`, `b_l = o + 1 + (l - 1) K`. -/
def bU (o K : ℕ) (l : ℕ) : ℕ := if l = 0 then 0 else o + 1 + (l - 1) * K

/-- The good positions of the tree model (`Segments.FlagTree.GoodAt` for the points of the process). -/
def goodA (π : Proc N Φ C) (T : Segments.FlagTree Φ) (lam0 α γ : ℝ) (r0 : ℕ) : ℕ → Φ → Prop :=
  fun i g => T.GoodAt π.P lam0 α γ r0 i g

/-- **The segments of the process are those of §4.3** (the tree model): the end cell after `l`
segments lies at the start of unit `b_l` of the path (or at the stopping level `τ`), and segment
`l+1` is selected iff `l ≥ 1` and the §4.3 segment of units `[b_l, b_{l+1})` is selected. -/
structure SegLink (π : Proc N Φ C) (T : Segments.FlagTree Φ) (dep : C → ℕ) (τ : Φ → ℕ)
    (lam0 lam α γ : ℝ) (r0 K Q B : ℕ) (g1 e e' : ℝ) (o : ℕ) : Prop where
  dep_le : ∀ l g, dep (π.cell l (π.S g)) ≤ τ g
  dep_iff : ∀ l g i, i < τ g → (dep (π.cell l (π.S g)) ≤ i ↔
    bU o K l ≤ Segments.U (T.pathOf τ lam0 lam (goodA π T lam0 α γ r0) g).st i)
  sel_iff : ∀ l g, π.selected l g ↔ 1 ≤ l ∧
    (T.pathOf τ lam0 lam (goodA π T lam0 α γ r0) g).Sel K Q B g1 e e' (bU o K (l + 1))

end HorizInfo
end Halving
