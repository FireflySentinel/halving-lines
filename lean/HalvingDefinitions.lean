module

public import Mathlib

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace Halving

structure Sweep (ι : Type*) where
  x : ι → ℝ
  y : ι → ℝ
  hx : Function.Injective x

namespace Sweep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Sweep ι)

def val (i : ι) (s : ℝ) : ℝ := s * C.x i - C.y i

def Generic (s : ℝ) : Prop := Function.Injective fun i => C.val i s

def marked (k : ℕ) (s : ℝ) : Finset ι :=
  univ.filter fun i => (univ.filter fun j => C.val i s < C.val j s).card < k

def Active (k : ℕ) (u v : ℝ) (i : ι) : Prop :=
  ∃ s t, u ≤ s ∧ s ≤ v ∧ u ≤ t ∧ t ≤ v ∧ C.Generic s ∧ C.Generic t ∧
    i ∈ C.marked k s ∧ i ∉ C.marked k t

def activity (k : ℕ) (u v : ℝ) : ℕ :=
  (univ.filter fun i => C.Active k u v i).card

end Sweep

structure Intervals {ι : Type*} [Fintype ι] (C : Sweep ι) (m : ℕ) where
  u : Fin m → ℝ
  v : Fin m → ℝ
  gen_u : ∀ i, C.Generic (u i)
  gen_v : ∀ i, C.Generic (v i)
  lt : ∀ i, u i < v i
  disj : ∀ i j, i < j → v i ≤ u j

def AValues (m : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m), 0 < N ∧
      ∀ t, a * N ≤ C.activity k (I.u t) (I.v t)}

def A (m : ℕ) : ℝ := sSup (AValues m)

structure SIntervals (n l : ℕ) where
  t₀ : Fin l → Fin n
  t₁ : Fin l → Fin n
  le : ∀ j, t₀ j ≤ t₁ j
  disj : ∀ j j', j < j' → t₁ j ≤ t₀ j'

def DValues (m : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m), 0 < N ∧
      ∀ t, a * N ≤ ((C.marked k (I.u t)) \ (C.marked k (I.v t))).card}

def Dfun (m : ℕ) : ℝ := sSup (DValues m)

def dExp : ℝ :=
  sSup ((fun l : ℕ => -Real.log (A l) / Real.log l) '' {l | 2 ≤ l})

namespace TSys

variable {n : ℕ}

def Inside {l : ℕ} (I : SIntervals n l) (t₀ t₁ : Fin n) : Prop := ∀ j, t₀ ≤ I.t₀ j ∧ I.t₁ j ≤ t₁

end TSys

namespace Flags

section

variable {κ : Type*} [Fintype κ]

def thrSet (x y : κ → ℝ) (σ θ : ℕ → ℝ) (j : ℕ) : Finset κ :=
  univ.filter fun i => θ j < σ j * x i - y i

structure IsThr (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a b : ℕ) : Prop where
  mono : ∀ j, a ≤ j → j < b → σ j < σ (j + 1)
  noTie : ∀ j, a ≤ j → j ≤ b → ∀ i, σ j * x i - y i ≠ θ j
  rank : ∀ j, a ≤ j → j ≤ b → (thrSet x y σ θ j).card = (thrSet x y σ θ a).card

end

structure StepSys (N : ℕ) where
  x : Fin N → ℝ
  y : Fin N → ℝ
  T : ℕ
  σ : ℕ → ℝ
  θ : ℕ → ℝ
  out : ℕ → Fin N
  inn : ℕ → Fin N
  hx : Function.Injective x
  thr : IsThr x y σ θ 0 T
  step : ∀ j < T, thrSet x y σ θ (j + 1) = thrSet x y σ θ j ∨
    (out j ∈ thrSet x y σ θ j ∧ inn j ∉ thrSet x y σ θ j ∧
      thrSet x y σ θ (j + 1) = insert (inn j) ((thrSet x y σ θ j).erase (out j)))
  sep : ∀ j < T, thrSet x y σ θ (j + 1) ≠ thrSet x y σ θ j → ∀ s ∈ Set.Icc (σ j) (σ (j + 1)), ∀ i,
    (i ∈ thrSet x y σ θ j → i ∈ thrSet x y σ θ (j + 1) →
      min (s * x (out j) - y (out j)) (s * x (inn j) - y (inn j)) < s * x i - y i) ∧
    (i ∉ thrSet x y σ θ j → i ∉ thrSet x y σ θ (j + 1) →
      s * x i - y i < max (s * x (out j) - y (out j)) (s * x (inn j) - y (inn j)))

namespace StepSys

variable {N : ℕ} (S : StepSys N)

def M (j : ℕ) : Finset (Fin N) := thrSet S.x S.y S.σ S.θ j

def exSlope (j : ℕ) : ℝ :=
  (S.y (S.inn j) - S.y (S.out j)) / (S.x (S.inn j) - S.x (S.out j))

end StepSys

structure FlagSetup (N : ℕ) extends StepSys N where
  m : ℕ
  u : ℕ → ℕ
  v : ℕ → ℕ
  uv : ∀ t < m, u t < v t
  vu : ∀ t, t + 1 < m → v t ≤ u (t + 1)
  vT : ∀ t < m, v t ≤ T
  c : ℕ
  c_pos : 0 < c
  dist : ∀ t < m, (thrSet x y σ θ (u t) \ thrSet x y σ θ (v t)).card = c
  exit : ℕ → Fin N → ℕ
  exit_spec : ∀ t < m, ∀ P ∈ thrSet x y σ θ (u t) \ thrSet x y σ θ (v t),
    u t ≤ exit t P ∧ exit t P < v t ∧ P ∈ thrSet x y σ θ (exit t P) ∧
      P ∉ thrSet x y σ θ (exit t P + 1)

namespace FlagSetup

variable {N : ℕ} (F : FlagSetup N)

def L (t : ℕ) : Finset (Fin N) := F.M (F.u t) \ F.M (F.v t)

def b : ℝ := (F.c : ℝ) / N

def flags : Finset (ℕ × Fin N) :=
  (range F.m ×ˢ univ).filter fun f => f.2 ∈ F.L f.1

def flagSlope (f : ℕ × Fin N) : ℝ := F.exSlope (F.exit f.1 f.2)

end FlagSetup

variable {N : ℕ}

def vl (x y : Fin N → ℝ) (i : Fin N) (s : ℝ) : ℝ := s * x i - y i

def topSet (x y : Fin N → ℝ) (k : ℕ) (s : ℝ) : Finset (Fin N) :=
  univ.filter fun i => (univ.filter fun j => vl x y i s < vl x y j s).card < k

def GenAt (x y : Fin N → ℝ) (s : ℝ) : Prop := Function.Injective fun i => vl x y i s

def csl (x y : Fin N → ℝ) (i j : Fin N) : ℝ := (y j - y i) / (x j - x i)

def PairGeneric (x y : Fin N → ℝ) : Prop :=
  ∀ a b a' b', a ≠ b → a' ≠ b' → ¬((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) →
    csl x y a b ≠ csl x y a' b'

def StepSys.FullSweep (F : StepSys N) : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ k < N ∧ ∀ j ≤ F.T,
    GenAt F.x F.y (F.σ j) ∧ F.M j = topSet F.x F.y k (F.σ j)) ∧
  (∀ a b, a ≠ b → ∃ j < F.T, csl F.x F.y a b ∈ Set.Ioo (F.σ j) (F.σ (j + 1))) ∧
  ∀ j < F.T, ∀ a b a' b', a ≠ b → a' ≠ b' →
    csl F.x F.y a b ∈ Set.Ioo (F.σ j) (F.σ (j + 1)) →
    csl F.x F.y a' b' ∈ Set.Ioo (F.σ j) (F.σ (j + 1)) →
      (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')

end Flags

namespace Forks

def cw (n : ℕ) : ℝ := 2 / 2 ^ n

def cidx (θ : ℝ) (n : ℕ) (x : ℝ) : ℤ := ⌊(x - θ) / cw n⌋

end Forks

namespace Segments

open Real

def nuOf (α g : ℝ) : ℝ := -logb 2 (1 - α) * g / 8

structure PathData where
  n : ℕ
  J : ℕ → ℝ
  maj : ℕ → Prop
  good : ℕ → Prop

namespace PathData

variable (D : PathData)

def mc (p : ℕ) : ℕ := ((range p).filter D.maj).card

def nM : ℕ := D.mc D.n

def itv (K p : ℕ) : Finset ℕ := (range p).filter fun i => D.mc p < D.mc (i + 1) + K

def itvInfo (K p : ℕ) : ℝ := ∑ i ∈ D.itv K p, D.J i

def uncov (K B p : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (D.itv K p).filter fun i => D.good i ∧ ∀ t ∈ F, ¬ (t ≤ i ∧ i < t + B)

def Cover (K B : ℕ) (ν Λ : ℝ) (p : ℕ) : Prop :=
  ∀ F : Finset ℕ, (∀ t ∈ F, ∀ i ∈ Ico t (t + B), i ∈ D.itv K p) →
    (∀ t ∈ F, ∀ t' ∈ F, t < t' → t + B ≤ t') →
    D.itvInfo K p ≤ F.card * ((B : ℝ) + 4 * logb 2 B) + ν * K + Λ * (D.uncov K B p F).card

def Sel (K B : ℕ) (g ν Λ : ℝ) (p : ℕ) : Prop :=
  p < D.n ∧ D.good p ∧ K + 1 ≤ D.mc p ∧
    g * K ≤ (((D.itv K p).filter D.good).card : ℝ) ∧ D.itvInfo K p ≤ Λ * K ∧
    D.Cover K B ν Λ p

end PathData

structure FlagLaw (Ω : Type*) where
  μ : Ω → ℝ
  key : ℕ → Ω → ℤ

namespace FlagLaw

variable {Ω : Type*} [Fintype Ω] (T : FlagLaw Ω) {β : Type*} (P : Ω → β)

def IsLeft (i : ℕ) (ω : Ω) : Prop := T.key (i + 1) ω = 2 * T.key i ω

def mass (s : Finset Ω) : ℝ := ∑ ω ∈ s, T.μ ω

def cellP (i : ℕ) (ω : Ω) : Finset Ω :=
  univ.filter fun ω' => P ω' = P ω ∧ T.key i ω' = T.key i ω

def cmP (i : ℕ) (ω : Ω) : ℝ := T.mass (T.cellP P i ω)

def leftSet (i : ℕ) (ω : Ω) : Finset Ω := (T.cellP P i ω).filter fun ω' => T.IsLeft i ω'

def leftP (i : ℕ) (ω : Ω) : ℝ := T.mass (T.leftSet P i ω) / T.cmP P i ω

def pP (i : ℕ) (ω : Ω) : ℝ := T.cmP P (i + 1) ω / T.cmP P i ω

def infoP (i : ℕ) (ω : Ω) : ℝ := -logb 2 (T.pP P i ω)

def triv : Ω → Unit := fun _ => ()

abbrev cm : ℕ → Ω → ℝ := T.cmP triv

abbrev left : ℕ → Ω → ℝ := T.leftP triv

abbrev J : ℕ → Ω → ℝ := T.infoP triv

def sb (i : ℕ) (ω : Ω) : ℝ := min (T.left i ω) (1 - T.left i ω)

def E (f : Ω → ℝ) : ℝ := ∑ ω, T.μ ω * f ω

def GoodAt (lam α γ : ℝ) (r i : ℕ) (ω : Ω) : Prop :=
  lam ≤ T.sb i ω ∧ ∃ kL kR : ℤ, kL / 2 ^ r = 2 * T.key i ω ∧ kR / 2 ^ r = 2 * T.key i ω + 1 ∧
    α * T.cmP P i ω ≤ T.mass ((T.cellP P i ω).filter fun ω' => T.key (i + 1 + r) ω' = kL) ∧
    α * T.cmP P i ω ≤ T.mass ((T.cellP P i ω).filter fun ω' => T.key (i + 1 + r) ω' = kR) ∧
    γ * 2 ^ (r + 1) ≤ (kR : ℝ) - kL - 1

def pathOf (τ : Ω → ℕ) (lam0 : ℝ) (good : ℕ → Ω → Prop) (ω : Ω) : PathData where
  n := τ ω
  J := fun i => T.J i ω
  maj := fun i => lam0 ≤ T.sb i ω
  good := fun i => good i ω

end FlagLaw

end Segments

namespace SlopeTree

open Segments Flags Forks

section

variable {N : ℕ} (F : FlagSetup N)

abbrev Fl := {f : ℕ × Fin N // f ∈ F.flags}

def ptF (f : Fl F) : Fin N := f.1.2

def RootOK (θ : ℝ) : Prop := θ ≤ 0 ∧ 1 < θ + 2 ∧ ∀ j ≤ F.T, θ ≤ F.σ j ∧ F.σ j < θ + 2

end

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

abbrev Φ : Type := Fl M.F

def pt : M.Φ → Fin M.N := ptF M.F

def L2 : ℝ := Real.logb 2 M.F.m

def thr : ℝ := Real.exp (-((1 + dExp) / 2 * Real.log M.F.m))

def T : FlagLaw M.Φ where
  μ := fun _ => 1 / (Fintype.card M.Φ : ℝ)
  key := fun i f => cidx M.θ i (M.F.flagSlope f.1)

def slopeCell (i : ℕ) (f : M.Φ) : Finset M.Φ :=
  univ.filter fun g => M.T.key i g = M.T.key i f

def stop (f : M.Φ) : ℕ :=
  sInf {i | ((M.slopeCell i f).card : ℝ) ≤ M.thr * Fintype.card M.Φ}

def stoppingCell (f : M.Φ) : Finset M.Φ := M.slopeCell (M.stop f) f

def stoppingEntropy : ℝ :=
  (∑ f, Real.log (Fintype.card M.Φ / (M.stoppingCell f).card)) /
    (Fintype.card M.Φ * Real.log 2)

def stoppingConditionalEntropy : ℝ :=
  (∑ f, Real.log (((univ.filter (fun g => M.pt g = M.pt f)).card : ℝ) /
    (univ.filter (fun g => M.pt g = M.pt f ∧ M.stoppingCell g = M.stoppingCell f)).card)) /
    (Fintype.card M.Φ * Real.log 2)

def good (lam0 α γ : ℝ) (r : ℕ) (i : ℕ) (f : M.Φ) : Prop := M.T.GoodAt M.pt lam0 α γ r i f

def path (lam0 α γ : ℝ) (r : ℕ) (f : M.Φ) : PathData :=
  M.T.pathOf M.stop lam0 (M.good lam0 α γ r) f

end TreeModel

end SlopeTree

namespace TreeInput

open SlopeTree Segments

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

def bM (o K : ℕ) (l : ℕ) : ℕ := if l = 0 then 0 else o + 2 + (l - 1) * K

variable (M : TreeModel) (σ : SegPar)

abbrev pth (g : M.Φ) : PathData := M.path σ.lam0 σ.α σ.γ σ.r0 g

def bpred (l : ℕ) (g : M.Φ) (i : ℕ) : Prop :=
  M.stop g ≤ i ∨ bM σ.o σ.K l ≤ (pth M σ g).mc (i + 1)

def dpt (l : ℕ) (g : M.Φ) : ℕ :=
  Nat.find (show ∃ i, bpred M σ l g i from ⟨M.stop g, Or.inl le_rfl⟩)

def cF (l : ℕ) (g : M.Φ) : ℕ × ℤ := (dpt M σ l g, M.T.key (dpt M σ l g) g)

def cellA (l : ℕ) (s : ℝ) : ℕ × ℤ :=
  if h : ∃ g : M.Φ, M.F.flagSlope g.1 = s then cF M σ l h.choose else (0, 0)

def parentA (l : ℕ) (c : ℕ × ℤ) : ℕ × ℤ :=
  if h : ∃ g : M.Φ, cF M σ (l + 1) g = c then cF M σ l h.choose else (0, 0)

def scA (c : ℕ × ℤ) : ℝ := M.θ + 2 * (c.2 : ℝ) / 2 ^ c.1

def wcA (c : ℕ × ℤ) : ℝ := 2 / 2 ^ c.1

def selA (k : ℕ) (p : Fin M.N) (c : ℕ × ℤ) : Bool :=
  decide (2 ≤ k ∧ ∃ g : M.Φ, M.pt g = p ∧ cF M σ k g = c ∧
    (pth M σ g).Sel σ.K σ.B σ.g1 (nuOf σ.α σ.g1) σ.Lam (dpt M σ k g))

end TreeInput

section

open SlopeTree Segments TreeInput

def selectedSegmentEnds (M : TreeModel) (σ : SegPar) (f : M.Φ) : Finset ℕ :=
  (range (M.stop f)).filter fun p =>
    (pth M σ f).Sel σ.K σ.B σ.g1 (nuOf σ.α σ.g1) σ.Lam p ∧
      ((pth M σ f).mc p - 1) % σ.K = σ.o

def segmentInformation (M : TreeModel) (f : M.Φ) (a p : ℕ) : ℝ :=
  -Real.logb 2 (M.T.cm p f / M.T.cm a f)

def paperGoodPosition (M : TreeModel) (σ : SegPar) (i : ℕ) (f : M.Φ) : Prop :=
  σ.lam0 ≤ M.T.sb i f ∧ ∃ kL kR : ℤ,
    kL / 2 ^ σ.r0 = 2 * M.T.key i f ∧ kR / 2 ^ σ.r0 = 2 * M.T.key i f + 1 ∧
    σ.α * M.T.cmP M.pt i f ≤ M.T.mass ((M.T.cellP M.pt i f).filter fun f' =>
      M.T.key (i + 1 + σ.r0) f' = kL) ∧
    σ.α * M.T.cmP M.pt i f ≤ M.T.mass ((M.T.cellP M.pt i f).filter fun f' =>
      M.T.key (i + 1 + σ.r0) f' = kR) ∧
    σ.γ * (2 : ℝ) ^ (σ.r0 + 1) ≤ (kR : ℝ) - kL - 1

def SegmentSelectionProperties (M : TreeModel) (σ : SegPar) : Prop :=
    (∀ (f f' : M.Φ) (p : ℕ), M.pt f' = M.pt f → M.T.key p f' = M.T.key p f →
      (p ∈ selectedSegmentEnds M σ f' ↔ p ∈ selectedSegmentEnds M σ f)) ∧
    ∀ (f : M.Φ) (p : ℕ), p ∈ selectedSegmentEnds M σ f →
      ∃ l : ℕ, 1 ≤ l ∧ dpt M σ (l + 1) f = p ∧ dpt M σ l f < p ∧
        p < M.stop f ∧
        ((Ico (dpt M σ l f) p).filter fun i => σ.lam0 ≤ M.T.sb i f).card = σ.K ∧
        paperGoodPosition M σ p f ∧
        σ.g1 * σ.K ≤ (((Ico (dpt M σ l f) p).filter fun i =>
          paperGoodPosition M σ i f).card : ℝ) ∧
        0 ≤ segmentInformation M f (dpt M σ l f) p ∧
        segmentInformation M f (dpt M σ l f) p ≤ σ.Lam * σ.K ∧
        ∀ F : Finset ℕ,
          (∀ t ∈ F, ∀ i ∈ Ico t (t + σ.B), i ∈ Ico (dpt M σ l f) p) →
          (∀ t ∈ F, ∀ t' ∈ F, t < t' → t + σ.B ≤ t') →
          segmentInformation M f (dpt M σ l f) p ≤
            F.card * ((σ.B : ℝ) + 4 * Real.logb 2 σ.B) + nuOf σ.α σ.g1 * σ.K +
              σ.Lam * (((Ico (dpt M σ l f) p).filter fun i =>
                paperGoodPosition M σ i f ∧
                  ∀ t ∈ F, ¬ (t ≤ i ∧ i < t + σ.B)).card : ℝ)

end

namespace Rectangles

section

variable {Ω : Type*} [Fintype Ω] {K : Type*} [DecidableEq K]

def massOf (μ : Ω → ℝ) (f : Ω → K) (a : K) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => f ω = a), μ ω

end

section

variable (δK : ℝ) (R : ℕ)

def Dh (h : ℕ) : ℝ := δK / 2 ^ h

def Zsc : ℝ := ∑ h ∈ range R, 1 / Dh δK h

def prD (h : ℕ) : ℝ := 1 / (Zsc δK R * Dh δK h)

def Dbar : ℝ := R / Zsc δK R

end

def dyadicCell (s ox oy wx wy : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℤ × ℤ :=
  (⌊(2 : ℝ) ^ j * (p.1 - ox) / wx⌋, ⌊(2 : ℝ) ^ j * ((p.2 - s * p.1) - oy) / wy⌋)

structure Grid (X C : Type*) where
  σ : X → ℝ
  cell : ℕ → X → C

namespace Grid

variable {X : Type*} [Fintype X] [DecidableEq X] {C : Type*} [DecidableEq C] (T : Grid X C)

def node (j : ℕ) (x : X) : Finset X := univ.filter (fun y => T.cell j y = T.cell j x)

def mass (j : ℕ) (x : X) : ℝ := ∑ y ∈ T.node j x, T.σ y

def Stops (D : ℝ) (j : ℕ) (x : X) : Prop :=
  T.mass j x ≤ (2 : ℝ) ^ (-D) ∨ (T.node j x).card ≤ 1

def leafLevel (D : ℝ) (x : X) : ℕ := sInf {j | T.Stops D j x}

def Heavy (D : ℝ) (j : ℕ) (x : X) : Prop := (2 : ℝ) ^ (-D) < T.mass j x

def IsTip (D : ℝ) (j : ℕ) (x : X) : Prop :=
  T.Heavy D j x ∧ ((T.node j x).card ≤ 1 ∨ ∀ y ∈ T.node j x, ¬ T.Heavy D (j + 1) y)

def singDepth : ℕ := sInf {j | ∀ x, (T.node j x).card ≤ 1}

def NonTermHeavy (D : ℝ) (j : ℕ) (a : C) : Prop :=
  ∃ x, T.cell j x = a ∧ T.Heavy D j x ∧ ¬ T.IsTip D j x

def heavyChild (D : ℝ) (j : ℕ) (a : C) : C :=
  if h : ∃ c, ∃ y, T.cell j y = a ∧ T.cell (j + 1) y = c ∧ T.Heavy D (j + 1) y then
    h.choose
  else a

def walkTipFuel (D : ℝ) : ℕ → ℕ → C → ℕ × C
  | 0, j, a => (j, a)
  | fuel + 1, j, a =>
    if T.NonTermHeavy D j a then walkTipFuel D fuel (j + 1) (T.heavyChild D j a) else (j, a)

def tipCell (D : ℝ) (j : ℕ) (a : C) : ℕ × C :=
  T.walkTipFuel D (T.singDepth - j) j a

def CtrSpec (k : ℕ) (a : C) (p : X) : Prop :=
  T.cell k p = a ∧
    (∀ q, T.cell k q = a → T.mass (k + 1) q ≤ T.mass (k + 1) p) ∧
    (0 < massOf T.σ (T.cell k) a → 0 < T.σ p)

variable [Nonempty X]

def ctrOf (k : ℕ) (a : C) : X :=
  if h : ∃ p, T.CtrSpec k a p then h.choose else Classical.arbitrary X

def cen (D : ℝ) (j : ℕ) (a : C) : X :=
  T.ctrOf (T.tipCell D j a).1 (T.tipCell D j a).2

end Grid

end Rectangles

namespace Process

inductive Lab (N : ℕ) where
  | none : Lab N
  | leaf (j : ℕ) (V : ℤ × ℤ) : Lab N
  | heavy (ctr : Fin N) (farX farY : Bool) : Lab N
  | single : Lab N

structure SegRec (N : ℕ) where
  v : ℤ
  sel : Bool
  lab : Lab N
  U : Finset (Fin N)
  X : ℝ × ℝ

instance (N : ℕ) : DecidableEq (SegRec N) := Classical.decEq _

def hcell {N : ℕ} (rs : List (SegRec N)) : ℝ × ℝ :=
  match rs.getLast? with
  | some r => r.X
  | none => (0, 1)

def Usp {N : ℕ} : List (SegRec N) → Finset (Fin N)
  | [] => univ
  | r :: rs => r.U ∩ Usp rs

def hx0 {N : ℕ} {C : Type} (h : C × List (SegRec N)) : ℝ := (hcell h.2).1

def hρ {N : ℕ} {C : Type} (h : C × List (SegRec N)) : ℝ := (hcell h.2).2

def rootW {N : ℕ} {C : Type} (h : C × List (SegRec N)) : ℝ := 2 * hρ h

def frac (J : ℕ) (a : Fin (2 ^ J)) (t : ℝ) : ℝ := ((a : ℕ) + Int.fract t) / 2 ^ J

structure Params where
  A : ℝ
  Cc : ℝ
  b0 : ℕ
  δK : ℝ
  nR : ℕ
  J : ℕ
  κ : ℝ
  tail : ℕ → Fin 2 → ℝ

structure Subdivision (N : ℕ) (Φ C : Type) extends Params where
  x : Fin N → ℝ
  y : Fin N → ℝ
  μ : Φ → ℝ
  P : Φ → Fin N
  S : Φ → ℝ
  cell : ℕ → ℝ → C
  parent : ℕ → C → C
  sc : C → ℝ
  wc : C → ℝ
  sel : ℕ → Fin N → C → Bool
  θ : ℕ → C × List (SegRec N) → Fin (2 ^ J) × Fin (2 ^ J) × Fin nR

namespace Subdivision

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (π : Subdivision N Φ C)

def sy (c : C) (p : Fin N) : ℝ := π.y p - π.sc c * π.x p

def sh (ρ : ℝ) (c : C) : ℝ := π.A * π.wc c * ρ

def vIdx (ρ : ℝ) (c : C) (p : Fin N) : ℤ := ⌊π.sy c p / π.sh ρ c⌋

def strip (ρ : ℝ) (c : C) (v : ℤ) : Finset (Fin N) :=
  univ.filter fun p => π.sy c p ∈ Set.Ico ((v : ℝ) * π.sh ρ c) (((v : ℝ) + 1) * π.sh ρ c)

def rootX (l : ℕ) (h : C × List (SegRec N)) : ℝ := hx0 h - frac π.J (π.θ l h).1 (π.tail l 0) * hρ h

def rootY (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) : ℝ :=
  (v : ℝ) * π.sh (hρ h) c - frac π.J (π.θ l h).2.1 (π.tail l 1) * π.sh (hρ h) c

def rootH (h : C × List (SegRec N)) (c : C) : ℝ := 2 * π.sh (hρ h) c

def scale (l : ℕ) (h : C × List (SegRec N)) : ℝ := Rectangles.Dh π.δK ((π.θ l h).2.2 : ℕ)

def cellAt (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (j : ℕ) (p : Fin N) : ℤ × ℤ :=
  Rectangles.dyadicCell (π.sc c) (π.rootX l h) (π.rootY l h c v) (rootW h) (π.rootH h c) j
    (π.x p, π.y p)

def histW (prev : Fin N → C → List (SegRec N)) (l : ℕ) (g : Φ) : C × List (SegRec N) :=
  (π.cell l (π.S g), prev (π.P g) (π.cell l (π.S g)))

def atomW (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) : Finset Φ :=
  univ.filter fun g => π.histW prev l g = h ∧ π.cell (l + 1) (π.S g) = c ∧
    π.vIdx (hρ h) c (π.P g) = v ∧ π.sel (l + 1) (π.P g) c = true

def locSet (h : C × List (SegRec N)) (c : C) (v : ℤ) : Finset (Fin N) :=
  (Usp h.2 ∩ π.strip (hρ h) c v).filter fun p => hx0 h ≤ π.x p ∧ π.x p < hx0 h + hρ h

def σraw (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) : ℝ :=
  ∑ g ∈ (π.atomW prev l h c v).filter (fun g => π.P g = p), π.μ g

def σZ (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) : ℝ :=
  ∑ p ∈ π.locSet h c v, π.σraw prev l h c v p

def σloc (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (q : {p // p ∈ π.locSet h c v}) : ℝ :=
  if 0 < π.σZ prev l h c v then π.σraw prev l h c v q.1 / π.σZ prev l h c v
  else 1 / (π.locSet h c v).card

def Good (h : C × List (SegRec N)) (c : C) (v : ℤ) (p : Fin N) : Prop :=
  p ∈ π.locSet h c v ∧ 0 < hρ h ∧ 0 < π.sh (hρ h) c

def grid (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) : Rectangles.Grid {q // q ∈ π.locSet h c v} (ℤ × ℤ) where
  σ := π.σloc prev l h c v
  cell := fun j q => π.cellAt l h c v j q.1

def lvl (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) : ℕ :=
  (π.grid prev l h c v).leafLevel (π.scale l h) ⟨p, hg.1⟩

def lmass (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) : ℝ :=
  (π.grid prev l h c v).mass (π.lvl prev l h c v p hg) ⟨p, hg.1⟩

def Reg (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) : Prop :=
  π.lmass prev l h c v p hg ≤ 2 ^ (-π.scale l h) ∧
    2 ^ (-(π.Cc * π.scale l h)) ≤ π.lmass prev l h c v p hg

def Vset (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (k : ℕ) (V : ℤ × ℤ) :
    Finset (Fin N) :=
  univ.filter fun p => π.cellAt l h c v k p = V

def newX (l : ℕ) (h : C × List (SegRec N)) (k : ℕ) (a : ℤ) : ℝ × ℝ :=
  (π.rootX l h + (a : ℝ) * (rootW h / 2 ^ k), rootW h / 2 ^ k)

def farX (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (j : ℕ) (p : Fin N) : Bool :=
  decide (π.κ * (rootW h / 2 ^ j) <
    |π.x p - (π.rootX l h + (((π.cellAt l h c v j p).1 : ℝ) + 1 / 2) * (rootW h / 2 ^ j))|)

def farY (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (j : ℕ) (p : Fin N) : Bool :=
  decide (π.κ * (π.rootH h c / 2 ^ j) <
    |π.sy c p - (π.rootY l h c v + (((π.cellAt l h c v j p).2 : ℝ) + 1 / 2) *
      (π.rootH h c / 2 ^ j))|)

def centre (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) : Fin N :=
  haveI : Nonempty {q // q ∈ π.locSet h c v} := ⟨⟨p, hg.1⟩⟩
  ((π.grid prev l h c v).cen (π.scale l h) (π.lvl prev l h c v p hg - 1)
    ((π.grid prev l h c v).cell (π.lvl prev l h c v p hg - 1) ⟨p, hg.1⟩)).1

def selRec (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) : SegRec N :=
  if π.Reg prev l h c v p hg then
    { v := v, sel := true,
      lab := .leaf (π.lvl prev l h c v p hg)
        (π.cellAt l h c v (π.lvl prev l h c v p hg + π.b0) p),
      U := π.strip (hρ h) c v ∩ π.Vset l h c v (π.lvl prev l h c v p hg + π.b0)
        (π.cellAt l h c v (π.lvl prev l h c v p hg + π.b0) p),
      X := π.newX l h (π.lvl prev l h c v p hg + π.b0)
        (π.cellAt l h c v (π.lvl prev l h c v p hg + π.b0) p).1 }
  else
    { v := v, sel := true,
      lab := if π.lmass prev l h c v p hg ≤ 2 ^ (-π.scale l h) then
          .heavy (π.centre prev l h c v p hg)
            (π.farX l h c v (π.lvl prev l h c v p hg - 1) p)
            (π.farY l h c v (π.lvl prev l h c v p hg - 1) p)
        else .single,
      U := π.strip (hρ h) c v,
      X := hcell h.2 }

def stepRec (l : ℕ) (prev : Fin N → C → List (SegRec N)) (h : C × List (SegRec N)) (p : Fin N)
    (c : C) : SegRec N :=
  if π.sel (l + 1) p c = true then
    if hg : π.Good h c (π.vIdx (hρ h) c p) p then π.selRec prev l h c (π.vIdx (hρ h) c p) p hg
    else { v := π.vIdx (hρ h) c p, sel := true, lab := .none,
           U := π.strip (hρ h) c (π.vIdx (hρ h) c p), X := hcell h.2 }
  else { v := π.vIdx (hρ h) c p, sel := false, lab := .none,
         U := π.strip (hρ h) c (π.vIdx (hρ h) c p), X := hcell h.2 }

def RecF : ℕ → Fin N → C → List (SegRec N)
  | 0 => fun _ _ => []
  | l + 1 => fun p c => RecF l p (π.parent l c) ++
      [π.stepRec l (RecF l) (π.parent l c, RecF l p (π.parent l c)) p c]

def hist (l : ℕ) (g : Φ) : C × List (SegRec N) := π.histW (π.RecF l) l g

def cOf (l : ℕ) (g : Φ) : C := π.cell (l + 1) (π.S g)

def vOf (l : ℕ) (g : Φ) : ℤ := π.vIdx (hρ (π.hist l g)) (π.cOf l g) (π.P g)

def uInfo (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) (j : ℕ) : ℝ :=
  let T := π.grid prev l h c v
  let x : {q // q ∈ π.locSet h c v} := ⟨p, hg.1⟩
  (-Real.logb 2 ((∑ q ∈ univ.filter (fun q => T.cell j q = T.cell j x ∧
    (T.cell (j + 1) q).1 = (T.cell (j + 1) x).1), T.σ q) / T.mass j x))

def informationAt (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N))
    (c : C) (v : ℤ) (p : Fin N) : ℝ :=
  if hg : π.Good h c v p then
    if π.sel (l + 1) p c = true ∧ π.Reg prev l h c v p hg then
      ∑ j ∈ range (π.lvl prev l h c v p hg), π.uInfo prev l h c v p hg j
    else 0
  else 0

def information (l : ℕ) (g : Φ) : ℝ :=
  π.informationAt (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)

def Hsum (n : ℕ) : ℝ := ∑ g, π.μ g * ∑ l ∈ range n, π.information l g

end Subdivision

open MeasureTheory

open scoped ENNReal

abbrev Tail (n : ℕ) := Fin n → Fin 2 → ℝ

def tailLaw (n : ℕ) : Measure (Tail n) :=
  Measure.pi fun _ => Measure.pi fun _ => volume.restrict (Set.Ico (0 : ℝ) 1)

def tailMean {n : ℕ} (f : Tail n → ℝ) : ℝ :=
  (∫⁻ t, ENNReal.ofReal (f t) ∂tailLaw n).toReal

end Process

namespace Choices

abbrev Shift (J : ℕ) := Fin (2 ^ J) × Fin (2 ^ J)

abbrev Draw (L R J : ℕ) := (Fin L → Fin R) × (Fin L → Shift J)

def uniform {J : ℕ} (_ : Shift J) : ℝ := (((2 : ℝ) ^ J) ^ 2)⁻¹

def wθ (L : ℕ) (δK : ℝ) {R J : ℕ} (ω : Draw L R J) : ℝ :=
  (∏ j, Rectangles.prD δK R (ω.1 j)) * ∏ j, uniform (ω.2 j)

def scl (L : ℕ) [NeZero L] {X : Type} (ω : Fin L → X) (l : ℕ) : X :=
  ω ⟨l % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne L))⟩

end Choices

namespace Prop3_8

open Filter Process SlopeTree TreeInput

def jA (A : ℝ) : ℕ := ⌈Real.logb 2 A⌉₊ + 2

def canonicalLength (M : TreeModel) (σ : SegPar) : ℕ :=
  (univ.sup fun g : M.Φ => (pth M σ g).nM) + 1

structure HorizontalSubdivision where
  M : TreeModel
  seg : SegPar
  params : Params
  length : ℕ
  length_ne : length ≠ 0
  A_ge_one : 1 ≤ params.A

def HorizontalSubdivision.sample (Q : HorizontalSubdivision) [NeZero Q.length]
    (ω : Choices.Draw Q.length Q.params.nR Q.params.J) :
    Subdivision Q.M.N Q.M.Φ (ℕ × ℤ) where
  toParams := Q.params
  x := Q.M.F.x
  y := Q.M.F.y
  μ := Q.M.T.μ
  P := Q.M.pt
  S := fun g => Q.M.F.flagSlope g.1
  cell := cellA Q.M Q.seg
  parent := parentA Q.M Q.seg
  sc := scA Q.M
  wc := wcA
  sel := selA Q.M Q.seg
  θ := fun l _ => ((Choices.scl Q.length ω.2 l).1, (Choices.scl Q.length ω.2 l).2,
    Choices.scl Q.length ω.1 l)

def HorizontalSubdivision.conditionalH (Q : HorizontalSubdivision) : ℝ :=
  letI : NeZero Q.length := ⟨Q.length_ne⟩
  ∑ ω, Choices.wθ Q.length Q.params.δK ω * (Q.sample ω).Hsum Q.length

def HorizontalSubdivision.withTail (Q : HorizontalSubdivision) (t : Tail Q.length) : HorizontalSubdivision :=
  { Q with params := { Q.params with tail := fun l => if h : l < Q.length then t ⟨l, h⟩ else 0 } }

def HorizontalSubdivision.H (Q : HorizontalSubdivision) : ℝ :=
  tailMean fun t : Tail Q.length => (Q.withTail t).conditionalH

structure HorizontalSlopeFamily where
  lam0 : ℝ
  α : ℝ
  γ : ℝ
  g0 : ℝ
  g : ℝ
  Λ0 : ℝ
  r0 : ℕ
  models : ℕ → TreeModel
  indices : ℕ → ℕ

def HorizontalSlopeFamily.valid (F : HorizontalSlopeFamily) : Prop :=
  0 < F.g0 ∧ StrictMono F.indices ∧ 0 < F.lam0 ∧ F.lam0 < 1 ∧
  0 < F.α ∧ F.α ≤ 1 / 2 ∧ 0 < F.γ ∧ F.γ < 1 ∧ 1 ≤ F.r0 ∧
  0 < F.g ∧ F.g < 1 ∧ 1 ≤ F.Λ0 ∧
  (∀ᶠ m in atTop, (F.models m).F.m = F.indices m ∧ (F.models m).N = (F.indices m) ^ 10) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
    (F.indices m : ℝ) ^ (-(dExp + ε)) ≤ (F.models m).F.b ∧
    (F.models m).F.b ≤ (F.indices m : ℝ) ^ (-(dExp - ε))) ∧
  (∀ᶠ B : ℕ in atTop, ∀ᶠ K : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    let M := F.models m
    0 < K ∧
    (F.g0 * (M.L2 / K) ≤ (∑ o ∈ range K, M.T.E (fun f =>
      ((selectedSegmentEnds M ⟨F.lam0, F.α, F.γ, F.r0, K, B, F.g, F.Λ0, o⟩ f).card : ℝ))) / K) ∧
    ∀ o < K, SegmentSelectionProperties M ⟨F.lam0, F.α, F.γ, F.r0, K, B, F.g, F.Λ0, o⟩)

structure HorizontalSubdivisionFamily where
  M : TreeModel
  K : ℕ
  δ : ℝ
  R : ℕ
  subdivisions : Fin K → HorizontalSubdivision

def HorizontalSubdivisionFamily.H (Q : HorizontalSubdivisionFamily) : ℝ :=
  (∑ o, (Q.subdivisions o).H) / Q.K

def HorizontalSubdivisionFamily.Ncal (Q : HorizontalSubdivisionFamily) : ℝ :=
  Q.M.L2 / Q.K

def HorizontalSubdivisionFamily.WStar (Q : HorizontalSubdivisionFamily) : ℝ :=
  Rectangles.Dbar (Q.δ * Q.K) Q.R * Q.Ncal

def paperSubdivision (F : HorizontalSlopeFamily) (C A : ℝ) (hA : 1 ≤ A) (κ : ℝ)
    (B : ℕ) (δ : ℝ) (R K m : ℕ) : HorizontalSubdivisionFamily where
  M := F.models m
  K := K
  δ := δ
  R := R
  subdivisions := fun o =>
    let M := F.models m
    let σ : SegPar := ⟨F.lam0, F.α, F.γ, F.r0, K, B, F.g, F.Λ0, o⟩
    { M := M
      seg := σ
      params := ⟨A, C, jA A, δ * K, R, 0, κ, 0⟩
      length := canonicalLength M σ
      length_ne := Nat.succ_ne_zero _
      A_ge_one := hA }

end Prop3_8

namespace Covariance

variable {Ω : Type*} [Fintype Ω]

def mass (μ : Ω → ℝ) (E : Set Ω) : ℝ := ∑ ω, E.indicator μ ω

def dcell (n : ℕ) (t : ℝ) : ℤ := ⌊(2 : ℝ) ^ n * t⌋

def dleft (n : ℕ) (t : ℝ) : ℝ := (dcell n t : ℝ) / 2 ^ n

def Zfun (s x y : Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ := y ω - dleft i (s ω) * x ω

end Covariance

namespace Prop7_1

variable {Ω : Type} [Fintype Ω] (σ : Ω → ℝ) (x y S : Ω → ℝ) (n : Ω → ℕ)

def scell (i : ℕ) (f : Ω) : ℤ := Covariance.dcell i (S f)

def xcell (j : ℕ) (f : Ω) : ℤ := Covariance.dcell j (x f)

def Zv (i : ℕ) : Ω → ℝ := Covariance.Zfun S x y i

def Rset (A : ℝ) (j : ℕ) (f : Ω) : Set Ω :=
  {f' | scell S (n f) f' = scell S (n f) f ∧ xcell x j f' = xcell x j f ∧
    |Zv x y S (n f) f' - Zv x y S (n f) f| ≤ A / 2 ^ (n f + j)}

def Admissible (Λ : ℝ) (K j : ℕ) (f : Ω) : Prop :=
  (2 : ℝ) ^ (-(Λ * K)) ≤ Covariance.mass σ {f' | xcell x (j + 1) f' = 2 * xcell x j f} ∧
  (2 : ℝ) ^ (-(Λ * K)) ≤ Covariance.mass σ {f' | xcell x (j + 1) f' = 2 * xcell x j f + 1}

def cstar (α : ℝ) : ℝ := -Real.logb 2 (1 - α)

def nu (α g : ℝ) : ℝ := cstar α * g / 8

end Prop7_1

namespace PaperIncidence

variable {Ω : Type} [Fintype Ω]

variable (σ : Ω → ℝ) (x y S : Ω → ℝ) (n : Ω → ℕ) (balanced : ℕ → ℤ → Prop)

abbrev point (f : Ω) : ℝ × ℝ := (x f, y f)

def good (α γ : ℝ) (r₀ i : ℕ) (f : Ω) : Prop :=
  balanced i (Prop7_1.scell S i f) ∧ ∃ kL kR : ℤ,
    kL / 2 ^ (r₀ - 1) = 2 * Prop7_1.scell S i f ∧
    kR / 2 ^ (r₀ - 1) = 2 * Prop7_1.scell S i f + 1 ∧
    α * Covariance.mass σ {f' | point x y f' = point x y f ∧
      Prop7_1.scell S i f' = Prop7_1.scell S i f} ≤
      Covariance.mass σ {f' | point x y f' = point x y f ∧ Prop7_1.scell S (i + r₀) f' = kL} ∧
    α * Covariance.mass σ {f' | point x y f' = point x y f ∧
      Prop7_1.scell S i f' = Prop7_1.scell S i f} ≤
      Covariance.mass σ {f' | point x y f' = point x y f ∧ Prop7_1.scell S (i + r₀) f' = kR} ∧
    γ * 2 ^ r₀ ≤ (kR : ℝ) - kL - 1

def goodPositions (α γ : ℝ) (r₀ : ℕ) (f : Ω) : Finset ℕ :=
  (range (n f)).filter (fun i => good σ x y S balanced α γ r₀ i f)

def satisfiesCover (α γ : ℝ) (r₀ B : ℕ) (ν Λ : ℝ) (K : ℕ) (f : Ω) (a : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ Λ * K ∧
    ∀ E : Finset ℕ, (∀ p ∈ E, p + B ≤ n f) → (∀ p ∈ E, ∀ p' ∈ E, p < p' → p + B ≤ p') →
      a ≤ E.card * ((B : ℝ) + 4 * Real.logb 2 B) + ν * K +
        Λ * (((goodPositions σ x y S n balanced α γ r₀ f).filter
          (fun i => ∀ p ∈ E, ¬ (p ≤ i ∧ i < p + B))).card)

end PaperIncidence
end Halving
