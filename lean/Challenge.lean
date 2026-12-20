module

public import Mathlib
public import HalvingDefinitions

@[expose] public section

namespace OAI

namespace PlanarHalving

abbrev Point := ℝ × ℝ

def orient (p q r : Point) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def GeneralPosition {n : ℕ} (P : Fin n → Point) : Prop :=
  Function.Injective P ∧ ∀ i j l, i ≠ j → j ≠ l → i ≠ l →
    orient (P i) (P j) (P l) ≠ 0

noncomputable def sideCount {n : ℕ} (P : Fin n → Point) (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun l => 0 < orient (P i) (P j) (P l)).card

noncomputable def halvingCount {n : ℕ} (P : Fin n → Point) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ sideCount P ij.1 ij.2 = (n - 2) / 2 ∧
      sideCount P ij.2 ij.1 = (n - 2) / 2).card

noncomputable def slope (p q : Point) : ℝ := (q.2 - p.2) / (q.1 - p.1)

def Generic {n : ℕ} (P : Fin n → Point) : Prop :=
  GeneralPosition P ∧
  (∀ i j, i ≠ j → (P i).1 ≠ (P j).1) ∧
  (∀ i j a b, i < j → a < b → slope (P i) (P j) = slope (P a) (P b) →
    i = a ∧ j = b) ∧
  (∀ i j a b c d, i < j → a < b → c < d →
    (i, j) ≠ (a, b) → (c, d) ≠ (i, j) → (c, d) ≠ (a, b) →
    ∀ z : Point, z ∈ openSegment ℝ (P i) (P j) →
      z ∈ openSegment ℝ (P a) (P b) → z ∉ segment ℝ (P c) (P d))

noncomputable def belowCount {n : ℕ} (P : Fin n → Point) (i j : Fin n) : ℕ :=
  let s := slope (P i) (P j)
  (Finset.univ.filter fun l => (P l).2 - s * (P l).1 <
    (P i).2 - s * (P i).1).card
noncomputable def switchCount {n : ℕ} (P : Fin n → Point) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ 0 < k ∧ k < n ∧ belowCount P ij.1 ij.2 = k - 1).card
end PlanarHalving

end OAI

namespace Halving

abbrev Pt := ℝ × ℝ

def orient (p q r : Pt) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def NoThreeCollinear (S : Finset Pt) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0
def IsHalving (S : Finset Pt) (p q : Pt) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
    2 * (S.filter fun r => 0 < orient p q r).card + 2 = S.card ∧
    2 * (S.filter fun r => orient p q r < 0).card + 2 = S.card

open Classical in
noncomputable def halvingLines (S : Finset Pt) : Finset (Finset Pt) :=
  (S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsHalving S p q

noncomputable def h (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset Pt, S.card = n ∧ NoThreeCollinear S ∧ (halvingLines S).card = k}

end Halving

namespace Halving

open Finset

def IsKSet (S : Finset Pt) (k : ℕ) (T : Finset Pt) : Prop :=
  T ⊆ S ∧ T.card = k ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    (∀ p ∈ T, a * p.1 + b * p.2 < c) ∧ ∀ p ∈ S, p ∉ T → c < a * p.1 + b * p.2

open Classical in
noncomputable def kSets (S : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  (S.powersetCard k).filter fun T => IsKSet S k T

end Halving

namespace Halving
theorem dExp_eq_one : dExp = 1 := by
  sorry

theorem h_lower (n : ℕ) (hn : Even n) : n / 2 ≤ h n := by
  sorry

section Main

open Filter Topology

theorem h_upper (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (h n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
  sorry

theorem h_exponent :
    Tendsto (fun k : ℕ => Real.log (h (2 * k)) / Real.log (2 * k)) atTop (𝓝 1) := by
  sorry
end Main

section OAIStatement

open OAI.PlanarHalving

theorem switch_near_linear (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ P : Fin n → Point, Generic P →
      ∀ k : ℕ, k ≤ n → (switchCount P k : ℝ) ≤ C * (n : ℝ) ^ (1 + δ) := by
  sorry

theorem halving_near_linear (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, Even n → n₀ ≤ n → ∀ P : Fin n → Point,
      GeneralPosition P → (halvingCount P : ℝ) ≤ C * (n : ℝ) ^ (1 + δ) := by
  sorry
end OAIStatement

section KSets

open Finset
theorem kSets_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S → ∀ k : ℕ, 1 ≤ k → 2 * k ≤ S.card →
      ((kSets S k).card : ℝ) ≤ C * S.card * (k : ℝ) ^ ε := by
  sorry

end KSets

section ELSS

open Filter

theorem h_littleO (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => (h n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  sorry

end ELSS

section Edges

open Finset

def IsKEdge (S : Finset Pt) (k : ℕ) (p q : Pt) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
    ((S.filter fun r => 0 < orient p q r).card = k ∨
      (S.filter fun r => orient p q r < 0).card = k)

open Classical in
noncomputable def kEdges (S : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  (S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsKEdge S k p q

theorem kEdges_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S → ∀ k : ℕ, 2 * (k + 1) ≤ S.card →
      ((kEdges S k).card : ℝ) ≤ C * S.card * ((k + 1 : ℕ) : ℝ) ^ ε := by
  sorry

end Edges

section Levels

open Finset Filter Topology

def lineValue {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) (s : ℝ) : ℝ :=
  a i * s + b i

open Classical in
noncomputable def levelBelow {n : ℕ} (a b : Fin n → ℝ) (p : ℝ × ℝ) : ℕ :=
  (univ.filter fun r => lineValue a b r p.1 < p.2).card

def kLevel {n : ℕ} (a b : Fin n → ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  closure {p | (∃ i, lineValue a b i p.1 = p.2) ∧ levelBelow a b p = k}

noncomputable def lineIntersection {n : ℕ} (a b : Fin n → ℝ) (i j : Fin n) : ℝ × ℝ :=
  let s := (b i - b j) / (a j - a i)
  (s, lineValue a b i s)

open Classical in
noncomputable def kLevelVertices {n : ℕ} (a b : Fin n → ℝ) (k : ℕ) : Finset (ℝ × ℝ) :=
  (((univ : Finset (Fin n × Fin n)).filter fun ij => ij.1 ≠ ij.2).image
    fun ij => lineIntersection a b ij.1 ij.2).filter fun p => p ∈ kLevel a b k

theorem kLevel_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ a b : Fin n → ℝ,
      Function.Injective a →
      (∀ s i j r, i ≠ j → i ≠ r → j ≠ r →
        lineValue a b i s = lineValue a b j s → lineValue a b i s ≠ lineValue a b r s) →
      ∀ k : ℕ, 2 * k + 1 ≤ n →
      ((kLevelVertices a b k).card : ℝ) ≤ C * n * ((k + 1 : ℕ) : ℝ) ^ ε := by
  sorry

end Levels

section PackingTheorem

open Finset Set

namespace Sweep

variable {ι : Type*} [Fintype ι] (X : Sweep ι)

def ActiveOn (k : ℕ) (I : Set ℝ) (i : ι) : Prop :=
  ∃ s t, s ∈ I ∧ t ∈ I ∧ X.Generic s ∧ X.Generic t ∧
    i ∈ X.marked k s ∧ i ∉ X.marked k t

open Classical in
noncomputable def activityOn (k : ℕ) (I : Set ℝ) : ℝ :=
  ((univ.filter (X.ActiveOn k I)).card : ℝ) / Fintype.card ι

end Sweep

theorem packing_theorem (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧
    ∀ (N k m : ℕ) (X : Sweep (Fin N)),
      (∀ i j a b : Fin N, i < j → a < b →
        (X.y j - X.y i) / (X.x j - X.x i) =
        (X.y b - X.y a) / (X.x b - X.x a) → i = a ∧ j = b) →
      1 ≤ k → k < N → 1 ≤ m →
      ∀ I : Fin m → Set ℝ, (∀ j, (I j).OrdConnected) →
        (∀ i j, i ≠ j → Disjoint (interior (I i)) (interior (I j))) →
        ∃ j, X.activityOn k (I j) ≤ Cε * (m : ℝ) ^ (-1 + ε) := by
  sorry

end PackingTheorem

section Exponents

open Finset Filter Topology

def Sweep.PaperGeneric {N : ℕ} (C : Sweep (Fin N)) : Prop :=
  ∀ i j a b : Fin N, i < j → a < b →
    (C.y j - C.y i) / (C.x j - C.x i) =
      (C.y b - C.y a) / (C.x b - C.x a) → i = a ∧ j = b

def Sweep.SampleActive {N : ℕ} (C : Sweep (Fin N)) (S : Finset ℝ) (k : ℕ)
    (u v : ℝ) (i : Fin N) : Prop :=
  ∃ s ∈ S, ∃ r ∈ S, u ≤ s ∧ s ≤ v ∧ u ≤ r ∧ r ≤ v ∧
    i ∈ C.marked k s ∧ i ∉ C.marked k r

open Classical in
noncomputable def Sweep.sampleActivity {N : ℕ} (C : Sweep (Fin N))
    (S : Finset ℝ) (k : ℕ) (u v : ℝ) : ℕ :=
  (univ.filter fun i => C.SampleActive S k u v i).card

def PaperAValues (m : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m)
    (S : Finset ℝ),
    C.PaperGeneric ∧ 1 ≤ k ∧ k < N ∧
    (∀ s ∈ S, C.Generic s) ∧
    (∀ t, I.u t ∈ S ∧ I.v t ∈ S) ∧
    ∀ t, a * N ≤ C.sampleActivity S k (I.u t) (I.v t)}

noncomputable def PaperA (m : ℕ) : ℝ := sSup (PaperAValues m)

def PaperPsiValues (m : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m)
    (S : Finset ℝ),
    C.PaperGeneric ∧ 1 ≤ k ∧ k < N ∧
    (∀ s ∈ S, C.Generic s) ∧
    (∀ t, I.u t ∈ S ∧ I.v t ∈ S) ∧
    ∀ t, a * N ≤ ((C.marked k (I.u t)) \ (C.marked k (I.v t))).card}

noncomputable def PaperPsi (m : ℕ) : ℝ := sSup (PaperPsiValues m)

noncomputable def paperExponent : ℝ :=
  sSup ((fun l : ℕ => -Real.log (PaperA l) / Real.log l) '' {l | 2 ≤ l})

theorem paper_lemma2_1 :
    ∃ d ∈ Set.Icc (1 / 2 : ℝ) 1,
      Tendsto (fun m : ℕ => -Real.log (PaperA m) / Real.log m) atTop (𝓝 d) ∧
      Tendsto (fun m : ℕ => -Real.log (PaperPsi m) / Real.log m) atTop (𝓝 d) ∧
      (∀ q : ℝ, 1 / d < q →
        ∃ Cq : ℝ, 0 < Cq ∧
          ∀ {N n l : ℕ} (C : Sweep (Fin N)), C.PaperGeneric →
          ∀ k : ℕ, 1 ≤ k → k < N →
          ∀ s : Fin n → ℝ, StrictMono s → (∀ t, C.Generic (s t)) →
          ∀ {i j : Fin n} (J : SIntervals n l), TSys.Inside J i j →
          ∑ t, ((C.sampleActivity (univ.image s) k (s (J.t₀ t)) (s (J.t₁ t)) : ℝ) / N) ^ q ≤
            Cq * ((C.sampleActivity (univ.image s) k (s i) (s j) : ℝ) / N) ^ q) := by
  sorry

theorem paper_lemma2_2 {q : ℝ} (hq : 1 / paperExponent < q) :
    ∃ Cq : ℝ, 0 < Cq ∧
      ∀ {N n l : ℕ} (C : Sweep (Fin N)), C.PaperGeneric →
      ∀ k : ℕ, 1 ≤ k → k < N →
      ∀ s : Fin n → ℝ, StrictMono s → (∀ t, C.Generic (s t)) →
      ∀ {i j : Fin n} (J : SIntervals n l), i ≤ j → TSys.Inside J i j →
      ∀ bbar : ℝ, (∀ t, (C.sampleActivity (univ.image s) k (s (J.t₀ t)) (s (J.t₁ t)) : ℝ) / N ≤ bbar) →
      ∑ t, ((C.sampleActivity (univ.image s) k (s (J.t₀ t)) (s (J.t₁ t)) : ℝ) / N) ^ q ≤
        Cq * ((C.sampleActivity (univ.image s) k (s i) (s j) : ℝ) / N) *
          max (((C.marked k (s i) \ C.marked k (s j)).card : ℝ) / N) bbar ^ (q - 1) := by
  sorry

theorem PaperA_eq_A {m : ℕ} (hm : 1 ≤ m) : PaperA m = A m := by
  sorry

theorem PaperPsi_eq_Dfun {m : ℕ} (hm : 1 ≤ m) : PaperPsi m = Dfun m := by
  sorry

theorem paperExponent_eq_dExp : paperExponent = dExp := by
  sorry

theorem paperExponent_eq_one : paperExponent = 1 := by
  sorry

end Exponents

section Selection

open Finset Real Filter Flags Segments SlopeTree TreeInput

theorem paper_windows :
    ∃ (Nf : ℕ → ℕ) (F : ∀ m, FlagSetup (Nf m)),
      (∀ᶠ m : ℕ in atTop, (F m).m = m ∧ Nf m = m ^ 10 ∧
        PairGeneric (F m).x (F m).y ∧ (∀ i, 0 < (F m).x i ∧ (F m).x i < 1) ∧
        (∀ j ≤ (F m).T, 0 < (F m).σ j ∧ (F m).σ j < 1) ∧ (F m).toStepSys.FullSweep) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
        (m : ℝ) ^ (-(dExp + ε)) ≤ (F m).b ∧ (F m).b ≤ (m : ℝ) ^ (-(dExp - ε))) := by
  sorry

theorem paper_segments (hd : dExp < 1)
    (Nf : ℕ → ℕ) (F : ∀ m, FlagSetup (Nf m))
    (hF : ∀ᶠ m : ℕ in atTop, (F m).m = m ∧ Nf m = m ^ 10 ∧
      PairGeneric (F m).x (F m).y ∧ (∀ i, 0 < (F m).x i ∧ (F m).x i < 1) ∧
      (∀ j ≤ (F m).T, 0 < (F m).σ j ∧ (F m).σ j < 1))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ (-(dExp + ε)) ≤ (F m).b ∧ (F m).b ≤ (m : ℝ) ^ (-(dExp - ε))) :
    ∃ (lam0 α γ g0 g Λ : ℝ) (r : ℕ),
      0 < lam0 ∧ lam0 < 1 ∧ 0 < α ∧ α ≤ 1 / 2 ∧ 0 < γ ∧ γ < 1 ∧ 2 ≤ r ∧
      0 < g0 ∧ 0 < g ∧ g < 1 ∧ 1 ≤ Λ ∧
      ∃ (φ : ℕ → ℕ) (θ : ℕ → ℝ), StrictMono φ ∧
        ∃ (hφ : ∀ m, (F (φ m)).m = φ m ∧ Nf (φ m) = (φ m) ^ 10 ∧
          0 < (F (φ m)).m ∧ RootOK (F (φ m)) (θ m) ∧
          PairGeneric (F (φ m)).x (F (φ m)).y ∧
          (∀ i, 0 < (F (φ m)).x i ∧ (F (φ m)).x i < 1) ∧
          (∀ j ≤ (F (φ m)).T, 0 < (F (φ m)).σ j ∧ (F (φ m)).σ j < 1)),
          let M : ℕ → TreeModel := fun m =>
            ⟨Nf (φ m), F (φ m), (hφ m).2.2.1, θ m, (hφ m).2.2.2.1,
              (hφ m).2.2.2.2.1, (hφ m).2.2.2.2.2.1, (hφ m).2.2.2.2.2.2⟩
          ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K →
            ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
              0 < K ∧
              (g0 * ((M m).L2 / K) ≤
                (∑ o ∈ range K, (M m).T.E (fun f =>
                  ((selectedSegmentEnds (M m) ⟨lam0, α, γ, r - 1, K, B, g, Λ, o⟩ f).card : ℝ))) / K) ∧
              ∀ o < K, SegmentSelectionProperties (M m) ⟨lam0, α, γ, r - 1, K, B, g, Λ, o⟩ := by
  sorry

end Selection

section Horizontal

open Filter Prop3_8

theorem paper_prop3_6 (hd : dExp < 1) (F : HorizontalSlopeFamily) (hF : F.valid)
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ : ζ < (1 - dExp) * F.g0 / 10) :
    ∃ C₀ : ℝ, 4 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ A₀ : ℝ, ∃ hA₀ : 1 ≤ A₀, ∀ A : ℝ, ∀ hA : A₀ ≤ A,
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1 / 2 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    ∃ q₀ : ℝ, 1 / dExp < q₀ ∧ ∀ q : ℝ, 1 / dExp < q → q ≤ q₀ →
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
    1 ≤ Rectangles.Dh (δ * K) (R - 1) ∧
    ∀ᶠ m in atTop,
      let Q := paperSubdivision F C A (hA₀.trans hA) κ B δ R K m
      0 < Q.WStar ∧ (1 - dExp) * F.g0 / 2 * Q.WStar ≤ Q.H := by
  sorry

theorem paper_prop3_7 (hd : dExp < 1) (F : HorizontalSlopeFamily) (hF : F.valid)
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ : ζ < (1 - dExp) * F.g0 / 10) :
    ∃ C₀ : ℝ, 4 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ A₀ : ℝ, ∃ hA₀ : 1 ≤ A₀, ∀ A : ℝ, ∀ hA : A₀ ≤ A,
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1 / 2 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    ∃ q₀ : ℝ, 1 / dExp < q₀ ∧ ∀ q : ℝ, 1 / dExp < q → q ≤ q₀ →
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
    1 ≤ Rectangles.Dh (δ * K) (R - 1) ∧
    ∀ᶠ m in atTop,
      let Q := paperSubdivision F C A (hA₀.trans hA) κ B δ R K m
      0 < Q.WStar ∧ Q.H ≤ ζ * Q.WStar := by
  sorry

theorem paper_horizontal_estimates (hd : dExp < 1) (F : HorizontalSlopeFamily) (hF : F.valid)
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ : ζ < (1 - dExp) * F.g0 / 10) :
    ∃ C₀ : ℝ, 4 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ A₀ : ℝ, ∃ hA₀ : 1 ≤ A₀, ∀ A : ℝ, ∀ hA : A₀ ≤ A,
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1 / 2 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    ∃ q₀ : ℝ, 1 / dExp < q₀ ∧ ∀ q : ℝ, 1 / dExp < q → q ≤ q₀ →
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
    1 ≤ Rectangles.Dh (δ * K) (R - 1) ∧
    ∀ᶠ m in atTop,
      let Q := paperSubdivision F C A (hA₀.trans hA) κ B δ R K m
      0 < Q.WStar ∧ (1 - dExp) * F.g0 / 2 * Q.WStar ≤ Q.H ∧ Q.H ≤ ζ * Q.WStar := by
  sorry

end Horizontal

section Terminal

open Filter Topology SlopeTree Forks

theorem paper_cor4_3 (hd : dExp < 1) (M : ℕ → TreeModel)
    (hm : ∀ᶠ m : ℕ in atTop, (M m).F.m = m)
    (hN : ∀ᶠ m : ℕ in atTop, (M m).N = m ^ 10)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ (-(dExp + ε)) ≤ (M m).F.b ∧
      (M m).F.b ≤ (m : ℝ) ^ (-(dExp - ε))) :
    Tendsto (fun m : ℕ => (M m).stoppingEntropy / (M m).L2) atTop
      (𝓝 ((1 + dExp) / 2)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ((1 + dExp) / 2 - dExp - ε) * (M m).L2 ≤ (M m).stoppingConditionalEntropy := by
  sorry

end Terminal

section Incidence

open Classical Finset PaperIncidence

theorem paper_incidence {α γ g κx A Λ ε₁ : ℝ} {r₀ : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hr₀ : 1 ≤ r₀)
    (hg0 : 0 < g) (hg1 : g < 1) (hκ0 : 0 < κx) (hκ1 : κx < 1)
    (hA : 1 ≤ A) (hΛ : 1 ≤ Λ) (hε : 0 < ε₁) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ∃ C_B : ℝ, ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ∀ {Ω : Type} [Fintype Ω] (σ : Ω → ℝ) (x y S : Ω → ℝ) (n : Ω → ℕ)
        (balanced : ℕ → ℤ → Prop),
        (∀ f, 0 < σ f) → (∑ f, σ f = 1) →
        (∀ f, 0 ≤ x f ∧ x f < 1) → (∀ f, 0 ≤ S f ∧ S f < 1) →
        (∀ f f', Prop7_1.scell S (n f) f' = Prop7_1.scell S (n f) f → n f' = n f) →
        (∀ f i, balanced i (Prop7_1.scell S i f) → i < n f) →
        (∀ f, ((range (n f)).filter (fun i => balanced i (Prop7_1.scell S i f))).card ≤ K) →
      ∃ (E : Set Ω) (X : Ω → Finset ℕ),
        Covariance.mass σ E ≤ ε₁ ∧ ∑ f, σ f * ((X f).card : ℝ) ≤ C_B ∧
        ∀ f, f ∉ E → g * K ≤ ((goodPositions σ x y S n balanced α γ r₀ f).card : ℝ) →
          ∀ a : ℝ, satisfiesCover σ x y S n balanced α γ r₀ B (Prop7_1.nu α g) Λ K f a →
          ∀ j, Prop7_1.Admissible σ x Λ K j f → ∀ f', f' ∈ Prop7_1.Rset x y S n A j f →
          κx / 2 ^ j ≤ |x f - x f'| → j ∉ X f → j ∉ X f' →
            a + 4 * Prop7_1.nu α g * K ≤ -Real.logb 2 (Covariance.mass σ (Prop7_1.Rset x y S n A j f)) := by
  sorry

end Incidence

end Halving
