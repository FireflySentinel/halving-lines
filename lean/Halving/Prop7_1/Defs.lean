module

public import Halving.Covariance
public import Halving.MutualInfo.Info
public import Halving.MutualInfo.Numeric
public import Halving.MutualInfo.Tree
public import Halving.MutualInfo.Weights
public import Halving.MutualInfo.Lemma7_3
public import Halving.Likelihood
public import Halving.Prop7_1.CoverAbstract

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Prop7_1

open Finset

variable {Ω ρ : Type} [Fintype Ω] [DecidableEq ρ]

section Data

variable (σ : Ω → ℝ) (P : Ω → ρ) (x y S : Ω → ℝ) (n : Ω → ℕ) (balanced : ℕ → ℤ → Prop)

def scell (i : ℕ) (f : Ω) : ℤ := Covariance.dcell i (S f)

def xcell (j : ℕ) (f : Ω) : ℤ := Covariance.dcell j (x f)

structure Hyp (K : ℕ) : Prop where
  nonneg : ∀ f, 0 ≤ σ f
  total : ∑ f, σ f = 1
  x_mem : ∀ f, 0 ≤ x f ∧ x f < 1
  S_mem : ∀ f, 0 ≤ S f ∧ S f < 1
  xy_P : ∀ f f', P f = P f' → x f = x f' ∧ y f = y f'
  balanced_lt : ∀ f i, balanced i (scell S i f) → i < n f
  balanced_K : ∀ f, ((range (n f)).filter (fun i => balanced i (scell S i f))).card ≤ K

def good (α γ : ℝ) (r0 : ℕ) (i : ℕ) (f : Ω) : Prop :=
  balanced i (scell S i f) ∧ ∃ kL kR : ℤ, kL / 2 ^ r0 = 2 * scell S i f ∧
    kR / 2 ^ r0 = 2 * scell S i f + 1 ∧
    α * Covariance.mass σ {f' | P f' = P f ∧ scell S i f' = scell S i f} ≤
      Covariance.mass σ {f' | P f' = P f ∧ scell S (i + 1 + r0) f' = kL} ∧
    α * Covariance.mass σ {f' | P f' = P f ∧ scell S i f' = scell S i f} ≤
      Covariance.mass σ {f' | P f' = P f ∧ scell S (i + 1 + r0) f' = kR} ∧
    γ * 2 ^ (r0 + 1) ≤ (kR : ℝ) - kL - 1

def Gset (α γ : ℝ) (r0 : ℕ) (f : Ω) : Finset ℕ :=
  (range (n f)).filter (fun i => good σ P S balanced α γ r0 i f)

def Zv (i : ℕ) : Ω → ℝ := Covariance.Zfun S x y i

def Wv (j : ℕ) : Ω → ℝ := Covariance.Wfun S x y j

def Rset (A : ℝ) (j : ℕ) (f : Ω) : Set Ω :=
  {f' | scell S (n f) f' = scell S (n f) f ∧ xcell x j f' = xcell x j f ∧
    |Zv x y S (n f) f' - Zv x y S (n f) f| ≤ A / 2 ^ (n f + j)}

def Admissible (Λ : ℝ) (K j : ℕ) (f : Ω) : Prop :=
  (2 : ℝ) ^ (-(Λ * K)) ≤ Covariance.mass σ {f' | xcell x (j + 1) f' = 2 * xcell x j f} ∧
  (2 : ℝ) ^ (-(Λ * K)) ≤ Covariance.mass σ {f' | xcell x (j + 1) f' = 2 * xcell x j f + 1}

def Cover (α γ : ℝ) (r0 B : ℕ) (ν Λ : ℝ) (K : ℕ) (f : Ω) (a : ℝ) : Prop :=
  ∀ E : Finset ℕ, (∀ p ∈ E, p + B ≤ n f) → (∀ p ∈ E, ∀ p' ∈ E, p < p' → p + B ≤ p') →
    a ≤ E.card * ((B : ℝ) + 4 * Real.logb 2 B) + ν * K +
      Λ * (((Gset σ P S n balanced α γ r0 f).filter (fun i => ∀ p ∈ E, ¬ (p ≤ i ∧ i < p + B))).card)

def cstar (α : ℝ) : ℝ := -Real.logb 2 (1 - α)

def nu (α g : ℝ) : ℝ := cstar α * g / 8
end Data

section Labels

variable (σ : Ω → ℝ) (P : Ω → ρ) (x y S : Ω → ℝ)

def ccell (j : ℕ) (t : ℝ) : ℕ := if 0 ≤ t ∧ t < 1 then (Covariance.dcell j t).toNat else 0

def Xn (j : ℕ) (f : Ω) : ℕ := ccell j (x f)

def Sn (i : ℕ) (f : Ω) : ℕ := ccell i (S f)

def gc (t : ℝ) (k : ℤ) (v : ℝ) : ℤ := Covariance.gcell t ((2 : ℝ) ^ k) v

def lU (θW : ℕ → ℝ) (B : ℕ) (j i : ℕ) (f : Ω) : ℕ × ℕ × ℤ :=
  (Xn x j f, Sn S i f, gc (θW j) ((B : ℤ) - i - j) (Wv x y S j f))

def lA (θW : ℕ → ℝ) (r : ℕ) (j i : ℕ) (f : Ω) : ℕ × ℤ :=
  (Sn S (i + r) f, gc (θW j) (-((i + j + r : ℕ) : ℤ)) (Wv x y S j f))

def lV (θZ : ℕ → ℝ) (B : ℕ) (i j : ℕ) (f : Ω) : ℕ × ℕ × ℤ :=
  (Sn S i f, Xn x j f, gc (θZ i) ((B : ℤ) - i - j) (Zv x y S i f))

def lY (θZ : ℕ → ℝ) (r : ℕ) (i j : ℕ) (f : Ω) : ℕ × ℤ :=
  (Xn x (j + r) f, gc (θZ i) (-((i + j + r : ℕ) : ℤ)) (Zv x y S i f))
def lG (θW : ℕ → ℝ) (B r : ℕ) (i j : ℕ) (f : Ω) : ℕ × ℕ × ℤ × ℕ :=
  (Sn S i f, Xn x j f, gc (θW j) ((B : ℤ) - i - j) (Wv x y S j f), Xn x (j + r) f)

def Dij (θW θZ : ℕ → ℝ) (B r i j : ℕ) (f : Ω) : ℝ :=
  MutualInfo.klCond σ (lA x y S θW r j i) (Xn x (j + r)) (lU x y S θW B j i) f +
    MutualInfo.condExp σ (lG x y S θW B r i j) (fun f' =>
      if lV x y S θZ B i j f' = lV x y S θZ B i j f then
        MutualInfo.klCond σ (Sn S (i + r)) (lY x y S θZ r i j) (lV x y S θZ B i j) f'
      else 0) f

def gPS (i : ℕ) (f : Ω) : ρ × ℕ := (P f, Sn S i f)
def cand (r0 i : ℕ) (m : Fin (2 ^ (r0 + 1))) (f : Ω) : Prop :=
  Sn S (i + 1 + r0) f = 2 ^ (r0 + 1) * Sn S i f + (m : ℕ)
def SepFail (θZ : ℕ → ℝ) (B r0 Nj i : ℕ) (α ω : ℝ) (f : Ω) : Prop :=
  Likelihood.SepExc σ (lV x y S θZ B i) (gPS P S i) Nj (2 ^ (r0 + 1)) (cand S r0 i) α ω f
def lR (θZ : ℕ → ℝ) (B c k i : ℕ) (j : ℕ) (f : Ω) : ℕ × ℕ × ℤ :=
  (Sn S k f, Xn x j f, gc (θZ k) ((B : ℤ) + (c / 2 : ℕ) - i - j) (Zv x y S k f))

def RatFail (θZ : ℕ → ℝ) (B c Nj k i : ℕ) (f : Ω) : Prop :=
  ∃ j ≤ Nj, (2 : ℝ) ^ (10 * Real.logb 2 B) * Likelihood.pv σ (gPS P S k) (Sn S i) (Sn S i f) f <
    Likelihood.pv σ (lR x y S θZ B c k i j) (Sn S i) (Sn S i f) f
end Labels

abbrev Grid (Jmax Imax q p : ℕ) := (Fin Jmax → Fin (2 ^ (q + p))) × (Fin Imax → Fin (2 ^ (q + p)))
def θW {Jmax Imax q p : ℕ} (ζ : Grid Jmax Imax q p) (j : ℕ) : ℝ :=
  if h : j < Jmax then ((ζ.1 ⟨j, h⟩ : ℕ) : ℝ) / 2 ^ q else 0

def θZ {Jmax Imax q p : ℕ} (ζ : Grid Jmax Imax q p) (i : ℕ) : ℝ :=
  if h : i < Imax then ((ζ.2 ⟨i, h⟩ : ℕ) : ℝ) / 2 ^ q else 0

def pG (Jmax Imax q p : ℕ) : ℝ := 1 / ((2 : ℝ) ^ (q + p)) ^ (Jmax + Imax)

section Except

variable (x y S : Ω → ℝ)

def IntE (θW θZ : ℕ → ℝ) (ε₀ : ℝ) (B c i j k : ℕ) (f : Ω) : Prop :=
  ¬ Covariance.Interior (θW j) (2 ^ ((B : ℤ) - i - j)) ε₀ (Wv x y S j f) ∨
  ¬ Covariance.Interior (θZ i) (2 ^ ((B : ℤ) - i - j)) ε₀ (Zv x y S i f) ∨
  ¬ Covariance.Interior (θZ k) (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2))
      (Zv x y S k f) ∨
  ¬ Covariance.Interior (θW j) (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j)) ((2 ^ (c / 2) + 2) / 2 ^ c)
      (Wv x y S j f)

def fij (σ : Ω → ℝ) (θWj : ℝ) (c j : ℕ) (i : ℕ) (f : Ω) : ℝ :=
  Covariance.fval σ S x y θWj c j i f

end Except

section First

variable (S : Ω → ℝ) (balanced : ℕ → ℤ → Prop)

def hasBalanced (B i : ℕ) (f : Ω) : Prop := ∃ k ∈ Ico (i - B) i, balanced k (scell S k f)
def kOf (B i : ℕ) (f : Ω) : ℕ :=
  if h : ∃ k, k ∈ Ico (i - B) i ∧ balanced k (scell S k f) then Nat.find h else i

end First

def Eq7_13Concl (Ω : Type) [Fintype Ω] (c : ℕ) (ε₀ γ κ₀ ω χ C12 : ℝ) (B r : ℕ) : Prop :=
  ∀ (σ : Ω → ℝ) (s x y : Ω → ℝ) (f : Ω) (i j k : ℕ) (θW θZi θZk : ℝ)
    (ah : Ω → ℕ) (bh : Ω → ℕ) (wh : Ω → ℤ) (zh : Ω → ℤ) (β₁ β₂ : ℕ) (J₁ J₂ : Set ℝ),
    Covariance.Lemma7_2Local ε₀ γ κ₀ ω χ B r σ s x y f i j θW θZi ah bh wh zh β₁ β₂ J₁ J₂ →
    B ≤ i → k ≤ i → i ≤ k + B →
    Covariance.Interior θZk (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2))
      (Covariance.Zfun s x y k f) →
    Covariance.Interior θW (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j)) ((2 ^ (c / 2) + 2) / 2 ^ c)
      (Covariance.Wfun s x y j f) →
    (B : ℝ) - Real.logb 2 C12 -
        Real.logb 2 (Covariance.mass σ (Covariance.cellEv s i f ∩ Covariance.Gev s x y θZk B c i j k f) /
          Covariance.mass σ (Covariance.Gev s x y θZk B c i j k f)) ≤
      Covariance.fval σ s x y θW c j i f - Covariance.fval σ s x y θW c j (i - B) f
end Prop7_1
end Halving
