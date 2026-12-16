module

public import Halving.Covariance
public import Halving.MutualInfo
public import Halving.Likelihood
public import Halving.Prop3_1.CoverAbstract

/-!
# Proposition 3.1 (`prop:incidence`): the setting

§3 of the paper.  `σ` is any finitely supported probability distribution on flags `f = (P, S)`,
`P = (x, y)`, `0 ≤ x, S < 1` (here: weights on a finite type `Ω`, with the point `P f` a label
that determines `x f, y f`).  The tree of slopes is stopped at a finite partition into dyadic
cells (depth `n f`, determined by the slope prefix).  Major cells (at most `K` along a path),
good positions (`lem:good` form: two subintervals of depth `i + 1 + r₀`, one in each half of `S_i`,
at distance `≥ γ 2^{-i}`, each of conditional probability `≥ α` given `P, S_i`), the set
`R_j(f)` of (3.3), admissible `X_j` (both children of mass `≥ 2^{-ΛK}`), the covering
condition (3.4), the two terms `D_{ij}` of (3.7) (Lemma 3.3), the failures of Lemma 3.4, the
boundary exceptions of §3.3, and the uniform grid shifts.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Prop3_1

open Finset

variable {Ω ρ : Type} [Fintype Ω] [DecidableEq ρ]

/-! ## The data and the hypotheses of §3 -/

section Data

variable (σ : Ω → ℝ) (P : Ω → ρ) (x y S : Ω → ℝ) (n : Ω → ℕ) (major : ℕ → ℤ → Prop)

/-- The slope cell `S_i` (index of the dyadic interval of width `2^{-i}`). -/
def scell (i : ℕ) (f : Ω) : ℤ := Covariance.dcell i (S f)

/-- The horizontal cell `X_j`. -/
def xcell (j : ℕ) (f : Ω) : ℤ := Covariance.dcell j (x f)

/-- **The hypotheses of §3**: `σ` a probability, coordinates in `[0,1)`, the point determines
`x, y`, the stopping depth is determined by the slope prefix, major cells are nonterminal and at
most `K` along every path. -/
structure Hyp (K : ℕ) : Prop where
  nonneg : ∀ f, 0 ≤ σ f
  total : ∑ f, σ f = 1
  x_mem : ∀ f, 0 ≤ x f ∧ x f < 1
  S_mem : ∀ f, 0 ≤ S f ∧ S f < 1
  xy_P : ∀ f f', P f = P f' → x f = x f' ∧ y f = y f'
  stop : ∀ f f' i, scell S i f = scell S i f' → (i < n f ↔ i < n f')
  major_lt : ∀ f i, major i (scell S i f) → i < n f
  major_K : ∀ f, ((range (n f)).filter (fun i => major i (scell S i f))).card ≤ K

/-- **Good position** `i` of `f` (§3, `lem:good`): `S_i` is major and, conditionally on `P, S_i`,
two cells of depth `i + 1 + r₀`, one in each half of `S_i`, at distance `≥ γ 2^{-i}`, have
probability `≥ α` each. -/
def good (α γ : ℝ) (r0 : ℕ) (i : ℕ) (f : Ω) : Prop :=
  major i (scell S i f) ∧ ∃ kL kR : ℤ, kL / 2 ^ r0 = 2 * scell S i f ∧
    kR / 2 ^ r0 = 2 * scell S i f + 1 ∧
    α * Covariance.mass σ {f' | P f' = P f ∧ scell S i f' = scell S i f} ≤
      Covariance.mass σ {f' | P f' = P f ∧ scell S (i + 1 + r0) f' = kL} ∧
    α * Covariance.mass σ {f' | P f' = P f ∧ scell S i f' = scell S i f} ≤
      Covariance.mass σ {f' | P f' = P f ∧ scell S (i + 1 + r0) f' = kR} ∧
    γ * 2 ^ (r0 + 1) ≤ (kR : ℝ) - kL - 1

/-- The good positions `𝒢(f)`. -/
def Gset (α γ : ℝ) (r0 : ℕ) (f : Ω) : Finset ℕ :=
  (range (n f)).filter (fun i => good σ P S major α γ r0 i f)

/-- `Z_i = y - s_i x` (`s_i` the left end of `S_i`). -/
def Zv (i : ℕ) : Ω → ℝ := Covariance.Zfun S x y i

/-- `W_j = y - S (x - x_j)`. -/
def Wv (j : ℕ) : Ω → ℝ := Covariance.Wfun S x y j

/-- **(3.3)** `R_j(f)`: same last slope cell `S_n`, same `X_j`, and `|Z_n(f') - Z_n(f)| ≤ A 2^{-n-j}`. -/
def Rset (A : ℝ) (j : ℕ) (f : Ω) : Set Ω :=
  {f' | scell S (n f) f' = scell S (n f) f ∧ xcell x j f' = xcell x j f ∧
    |Zv x y S (n f) f' - Zv x y S (n f) f| ≤ A / 2 ^ (n f + j)}

/-- `X_j(f)` is admissible: both children have `σ`-mass at least `2^{-ΛK}`. -/
def Admissible (Λ : ℝ) (K j : ℕ) (f : Ω) : Prop :=
  (2 : ℝ) ^ (-(Λ * K)) ≤ Covariance.mass σ {f' | xcell x (j + 1) f' = 2 * xcell x j f} ∧
  (2 : ℝ) ^ (-(Λ * K)) ≤ Covariance.mass σ {f' | xcell x (j + 1) f' = 2 * xcell x j f + 1}

/-- **The covering condition (3.4)** for `f` and `a_*`: every family of disjoint intervals
`[p, p + B)` in `[0, n)`, with `u` good positions outside their union, satisfies
`a_* ≤ J (B + 4 log B) + ν K + Λ u`. -/
def Cover (α γ : ℝ) (r0 B : ℕ) (ν Λ : ℝ) (K : ℕ) (f : Ω) (a : ℝ) : Prop :=
  ∀ E : Finset ℕ, (∀ p ∈ E, p + B ≤ n f) → (∀ p ∈ E, ∀ p' ∈ E, p < p' → p + B ≤ p') →
    a ≤ E.card * ((B : ℝ) + 4 * Real.logb 2 B) + ν * K +
      Λ * (((Gset σ P S n major α γ r0 f).filter (fun i => ∀ p ∈ E, ¬ (p ≤ i ∧ i < p + B))).card)

/-- `c_* = -log₂(1 - α)`. -/
def cstar (α : ℝ) : ℝ := -Real.logb 2 (1 - α)

/-- `ν = c_* g / 8`. -/
def nu (α g : ℝ) : ℝ := cstar α * g / 8

end Data

/-! ## The labels of (3.7) and Lemma 3.3 -/

section Labels

variable (σ : Ω → ℝ) (P : Ω → ρ) (x y S : Ω → ℝ)

/-- A dyadic cell index as a natural number (`0` outside `[0,1)`), for `MutualInfo`. -/
def ccell (j : ℕ) (t : ℝ) : ℕ := if 0 ≤ t ∧ t < 1 then (Covariance.dcell j t).toNat else 0

/-- `X_j`, `MutualInfo` form. -/
def Xn (j : ℕ) (f : Ω) : ℕ := ccell j (x f)

/-- `S_i`, `MutualInfo` form. -/
def Sn (i : ℕ) (f : Ω) : ℕ := ccell i (S f)

/-- The cell of width `2^k` of the grid shifted by `t`. -/
def gc (t : ℝ) (k : ℤ) (v : ℝ) : ℤ := Covariance.gcell t ((2 : ℝ) ^ k) v

/-- `𝒰_i = (X_j, S_i, H)`, `H = [W_j]_{2^{B-i-j}}`. -/
def lU (θW : ℕ → ℝ) (B : ℕ) (j i : ℕ) (f : Ω) : ℕ × ℕ × ℤ :=
  (Xn x j f, Sn S i f, gc (θW j) ((B : ℤ) - i - j) (Wv x y S j f))

/-- `(S_{i+r}, [W_j]_{2^{-i-j-r}})`. -/
def lA (θW : ℕ → ℝ) (r : ℕ) (j i : ℕ) (f : Ω) : ℕ × ℤ :=
  (Sn S (i + r) f, gc (θW j) (-((i + j + r : ℕ) : ℤ)) (Wv x y S j f))

/-- `𝒱_j = (S_i, X_j, T)`, `T = [Z_i]_{2^{B-i-j}}`. -/
def lV (θZ : ℕ → ℝ) (B : ℕ) (i j : ℕ) (f : Ω) : ℕ × ℕ × ℤ :=
  (Sn S i f, Xn x j f, gc (θZ i) ((B : ℤ) - i - j) (Zv x y S i f))

/-- `(X_{j+r}, [Z_i]_{2^{-i-j-r}})`. -/
def lY (θZ : ℕ → ℝ) (r : ℕ) (i j : ℕ) (f : Ω) : ℕ × ℤ :=
  (Xn x (j + r) f, gc (θZ i) (-((i + j + r : ℕ) : ℤ)) (Zv x y S i f))

/-- `(S_i, X_j, H, X_{j+r})`. -/
def lG (θW : ℕ → ℝ) (B r : ℕ) (i j : ℕ) (f : Ω) : ℕ × ℕ × ℤ × ℕ :=
  (Sn S i f, Xn x j f, gc (θW j) ((B : ℤ) - i - j) (Wv x y S j f), Xn x (j + r) f)

/-- **`D_{ij}(f)`** (§3.2): the sum of the two left sides of (3.7) under `σ` conditioned on
`S_i, X_j`, with the cells `H, T, X_{j+r}` of `f`. -/
def Dij (θW θZ : ℕ → ℝ) (B r i j : ℕ) (f : Ω) : ℝ :=
  MutualInfo.klCond σ (lA x y S θW r j i) (Xn x (j + r)) (lU x y S θW B j i) f +
    MutualInfo.condExp σ (lG x y S θW B r i j) (fun f' =>
      if lV x y S θZ B i j f' = lV x y S θZ B i j f then
        MutualInfo.klCond σ (Sn S (i + r)) (lY x y S θZ r i j) (lV x y S θZ B i j) f'
      else 0) f

/-- The point and `S_i`. -/
def gPS (i : ℕ) (f : Ω) : ρ × ℕ := (P f, Sn S i f)

/-- The candidate cells of depth `i + 1 + r₀` inside `S_i`, by relative index. -/
def cand (r0 i : ℕ) (m : Fin (2 ^ (r0 + 1))) (f : Ω) : Prop :=
  Sn S (i + 1 + r0) f = 2 ^ (r0 + 1) * Sn S i f + (m : ℕ)

/-- **Lemma 3.4 (i)**, the failure at position `i`: some candidate cell has conditional probability
`≥ α` given `P, S_i` but `< ω` given `S_i, X_j, T` for some `j ≤ Nj`. -/
def SepFail (θZ : ℕ → ℝ) (B r0 Nj i : ℕ) (α ω : ℝ) (f : Ω) : Prop :=
  Likelihood.SepExc σ (lV x y S θZ B i) (gPS P S i) Nj (2 ^ (r0 + 1)) (cand S r0 i) α ω f

/-- `G_j = (S_k, X_j, [Z_k]_{2^{c/2} h})`, `h = 2^{B-i-j}`. -/
def lR (θZ : ℕ → ℝ) (B c k i : ℕ) (j : ℕ) (f : Ω) : ℕ × ℕ × ℤ :=
  (Sn S k f, Xn x j f, gc (θZ k) ((B : ℤ) + (c / 2 : ℕ) - i - j) (Zv x y S k f))

/-- **Lemma 3.4 (ii)**, the failure at the pair `(k, i)` (with `u = 10 log B`): for some `j ≤ Nj`,
`σ(S_i | G_j) > 2^u σ(S_i | P, S_k)` (the event `Likelihood.RatioExc`, written out). -/
def RatFail (θZ : ℕ → ℝ) (B c Nj k i : ℕ) (f : Ω) : Prop :=
  ∃ j ≤ Nj, (2 : ℝ) ^ (10 * Real.logb 2 B) * Likelihood.pv σ (gPS P S k) (Sn S i) (Sn S i f) f <
    Likelihood.pv σ (lR x y S θZ B c k i j) (Sn S i) (Sn S i f) f

end Labels

/-! ## The grids -/

/-- The grid shifts: for `j < Jmax` the `W_j`-grid and for `i < Imax` the `Z_i`-grid, each a
multiple of `2^{-q}` in `[0, 2^p)`, uniform. -/
abbrev Grid (Jmax Imax q p : ℕ) := (Fin Jmax → Fin (2 ^ (q + p))) × (Fin Imax → Fin (2 ^ (q + p)))

/-- The `W_j`-grid shift. -/
def θW {Jmax Imax q p : ℕ} (ζ : Grid Jmax Imax q p) (j : ℕ) : ℝ :=
  if h : j < Jmax then ((ζ.1 ⟨j, h⟩ : ℕ) : ℝ) / 2 ^ q else 0

/-- The `Z_i`-grid shift. -/
def θZ {Jmax Imax q p : ℕ} (ζ : Grid Jmax Imax q p) (i : ℕ) : ℝ :=
  if h : i < Imax then ((ζ.2 ⟨i, h⟩ : ℕ) : ℝ) / 2 ^ q else 0

/-- The uniform weight of one grid. -/
def pG (Jmax Imax q p : ℕ) : ℝ := 1 / ((2 : ℝ) ^ (q + p)) ^ (Jmax + Imax)

section Except

variable (x y S : Ω → ℝ)

/-- **The boundary exceptions** at `(i, j)` (§3.3): the interior conditions of Lemma 3.2 for `H, T`
(margin `ε₀`) and the two containments of (3.12) (with `k` the first major position, `i` if none). -/
def IntE (θW θZ : ℕ → ℝ) (ε₀ : ℝ) (B c i j k : ℕ) (f : Ω) : Prop :=
  ¬ Covariance.Interior (θW j) (2 ^ ((B : ℤ) - i - j)) ε₀ (Wv x y S j f) ∨
  ¬ Covariance.Interior (θZ i) (2 ^ ((B : ℤ) - i - j)) ε₀ (Zv x y S i f) ∨
  ¬ Covariance.Interior (θZ k) (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2))
      (Zv x y S k f) ∨
  ¬ Covariance.Interior (θW j) (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j)) ((2 ^ (c / 2) + 2) / 2 ^ c)
      (Wv x y S j f)

/-- `f_i(j) = -log σ(F_i(j))` (§3.3), `F_i(j) = (X_j, S_i, [W_j]_{2^{c-i-j}})`. -/
def fij (σ : Ω → ℝ) (θWj : ℝ) (c j : ℕ) (i : ℕ) (f : Ω) : ℝ :=
  Covariance.fval σ S x y θWj c j i f

end Except


section First

variable (S : Ω → ℝ) (major : ℕ → ℤ → Prop)

/-- Some position of ¤[i-B, i)¤ is major for ¤f¤. -/
def hasMajor (B i : ℕ) (f : Ω) : Prop := ∃ k ∈ Ico (i - B) i, major k (scell S k f)

/-- The first major position ¤k¤ of ¤[i-B, i)¤ (§3.3; ¤i¤ if there is none). -/
def kOf (B i : ℕ) (f : Ω) : ℕ :=
  if h : ∃ k, k ∈ Ico (i - B) i ∧ major k (scell S k f) then Nat.find h else i

end First

/-- The conclusion of Lemma 3.2 with (3.12) (¤Covariance.eq3_12¤) for fixed constants ¤C_loc, r, χ¤, on
a finite type ¤Ω¤ with natural-number and integer labels. -/
def Eq3_12Concl (Ω : Type) [Fintype Ω] (c : ℕ) (ε₀ γ κ₀ ω χ C12 : ℝ) (B r : ℕ) : Prop :=
  ∀ (σ : Ω → ℝ) (s x y : Ω → ℝ) (f : Ω) (i j k : ℕ) (θW θZi θZk : ℝ)
    (ah : Ω → ℕ) (bh : Ω → ℕ) (wh : Ω → ℤ) (zh : Ω → ℤ) (β₁ β₂ : ℕ) (J₁ J₂ : Set ℝ),
    Covariance.Lemma3_2Local ε₀ γ κ₀ ω χ B r σ s x y f i j θW θZi ah bh wh zh β₁ β₂ J₁ J₂ →
    B ≤ i → k ≤ i → i ≤ k + B →
    Covariance.Interior θZk (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2))
      (Covariance.Zfun s x y k f) →
    Covariance.Interior θW (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j)) ((2 ^ (c / 2) + 2) / 2 ^ c)
      (Covariance.Wfun s x y j f) →
    (B : ℝ) - Real.logb 2 C12 -
        Real.logb 2 (Covariance.mass σ (Covariance.cellEv s i f ∩ Covariance.Gev s x y θZk B c i j k f) /
          Covariance.mass σ (Covariance.Gev s x y θZk B c i j k f)) ≤
      Covariance.fval σ s x y θW c j i f - Covariance.fval σ s x y θW c j (i - B) f

end Prop3_1
end Halving
