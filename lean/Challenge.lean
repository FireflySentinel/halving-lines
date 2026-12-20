module

public import Halving.Proofs

@[expose] public section

namespace OAI

namespace PlanarHalving

example : Point = (ℝ × ℝ) := rfl

example (p q r : Point) : orient p q r =
  ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) := rfl

example {n : ℕ} (P : Fin n → Point) : GeneralPosition P =
  (Function.Injective P ∧ ∀ i j l, i ≠ j → j ≠ l → i ≠ l →
    orient (P i) (P j) (P l) ≠ 0) := rfl

example {n : ℕ} (P : Fin n → Point) (i j : Fin n) : sideCount P i j =
  ((Finset.univ.filter fun l => 0 < orient (P i) (P j) (P l)).card) := rfl

example {n : ℕ} (P : Fin n → Point) : halvingCount P =
  ((Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ sideCount P ij.1 ij.2 = (n - 2) / 2 ∧
      sideCount P ij.2 ij.1 = (n - 2) / 2).card) := rfl

example (p q : Point) : slope p q = (q.2 - p.2) / (q.1 - p.1) := rfl

example {n : ℕ} (P : Fin n → Point) : Generic P =
  (GeneralPosition P ∧
  (∀ i j, i ≠ j → (P i).1 ≠ (P j).1) ∧
  (∀ i j a b, i < j → a < b → slope (P i) (P j) = slope (P a) (P b) →
    i = a ∧ j = b) ∧
  (∀ i j a b c d, i < j → a < b → c < d →
    (i, j) ≠ (a, b) → (c, d) ≠ (i, j) → (c, d) ≠ (a, b) →
    ∀ z : Point, z ∈ openSegment ℝ (P i) (P j) →
      z ∈ openSegment ℝ (P a) (P b) → z ∉ segment ℝ (P c) (P d))) := rfl

example {n : ℕ} (P : Fin n → Point) (i j : Fin n) : belowCount P i j =
  (let s := slope (P i) (P j)
   (Finset.univ.filter fun l => (P l).2 - s * (P l).1 <
     (P i).2 - s * (P i).1).card) := rfl

example {n : ℕ} (P : Fin n → Point) (k : ℕ) : switchCount P k =
  ((Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ 0 < k ∧ k < n ∧ belowCount P ij.1 ij.2 = k - 1).card) := rfl

end PlanarHalving

end OAI

namespace Halving

example : Pt = (ℝ × ℝ) := rfl

example (p q r : Pt) : orient p q r =
  ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) := rfl

example (S : Finset Pt) : NoThreeCollinear S =
  (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0) := rfl

example (S : Finset Pt) (p q : Pt) : IsHalving S p q =
  (p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
    2 * (S.filter fun r => 0 < orient p q r).card + 2 = S.card ∧
    2 * (S.filter fun r => orient p q r < 0).card + 2 = S.card) := rfl

open Classical in
example (S : Finset Pt) : halvingLines S =
  ((S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsHalving S p q) := rfl

example (n : ℕ) : h n =
  (sSup {k | ∃ S : Finset Pt, S.card = n ∧ NoThreeCollinear S ∧ (halvingLines S).card = k}) := rfl

section Sets

open Finset

example (S : Finset Pt) (k : ℕ) (T : Finset Pt) : IsKSet S k T =
  (T ⊆ S ∧ T.card = k ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    (∀ p ∈ T, a * p.1 + b * p.2 < c) ∧ ∀ p ∈ S, p ∉ T → c < a * p.1 + b * p.2) := rfl

open Classical in
example (S : Finset Pt) (k : ℕ) : kSets S k =
  ((S.powersetCard k).filter fun T => IsKSet S k T) := rfl

end Sets

theorem dExp_eq_one : dExp = 1 :=
  Proof.dExp_eq_one

theorem h_lower (n : ℕ) (hn : Even n) : n / 2 ≤ h n :=
  Proof.h_lower n hn

section Main

open Filter Topology

theorem h_upper (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (h n : ℝ) ≤ (n : ℝ) ^ (1 + δ) :=
  Proof.h_upper δ hδ

theorem h_exponent :
    Tendsto (fun k : ℕ => Real.log (h (2 * k)) / Real.log (2 * k)) atTop (𝓝 1) :=
  Proof.h_exponent

end Main

section OAIStatement

open OAI.PlanarHalving

theorem switch_near_linear (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ P : Fin n → Point, Generic P →
      ∀ k : ℕ, k ≤ n → (switchCount P k : ℝ) ≤ C * (n : ℝ) ^ (1 + δ) :=
  Proof.switch_near_linear δ hδ

theorem halving_near_linear (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, Even n → n₀ ≤ n → ∀ P : Fin n → Point,
      GeneralPosition P → (halvingCount P : ℝ) ≤ C * (n : ℝ) ^ (1 + δ) :=
  Proof.halving_near_linear δ hδ

end OAIStatement

section KSets

open Finset
theorem kSets_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S → ∀ k : ℕ, 1 ≤ k → 2 * k ≤ S.card →
      ((kSets S k).card : ℝ) ≤ C * S.card * (k : ℝ) ^ ε :=
  Proof.kSets_upper ε hε

end KSets

section ELSS

open Filter

theorem h_littleO (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => (h n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) :=
  Proof.h_littleO ε hε

end ELSS

section Edges

open Finset

example (S : Finset Pt) (k : ℕ) (p q : Pt) : IsKEdge S k p q =
  (p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
    ((S.filter fun r => 0 < orient p q r).card = k ∨
      (S.filter fun r => orient p q r < 0).card = k)) := rfl

open Classical in
example (S : Finset Pt) (k : ℕ) : kEdges S k =
  ((S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsKEdge S k p q) := rfl

theorem kEdges_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S → ∀ k : ℕ, 2 * (k + 1) ≤ S.card →
      ((kEdges S k).card : ℝ) ≤ C * S.card * ((k + 1 : ℕ) : ℝ) ^ ε :=
  Proof.kEdges_upper ε hε

end Edges

section Levels

open Finset Filter Topology

example {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) (s : ℝ) : lineValue a b i s =
  (a i * s + b i) := rfl

open Classical in
example {n : ℕ} (a b : Fin n → ℝ) (p : ℝ × ℝ) : levelBelow a b p =
  ((univ.filter fun r => lineValue a b r p.1 < p.2).card) := rfl

example {n : ℕ} (a b : Fin n → ℝ) (k : ℕ) : kLevel a b k =
  (closure {p | (∃ i, lineValue a b i p.1 = p.2) ∧ levelBelow a b p = k}) := rfl

example {n : ℕ} (a b : Fin n → ℝ) (i j : Fin n) : lineIntersection a b i j =
  (let s := (b i - b j) / (a j - a i)
   (s, lineValue a b i s)) := rfl

open Classical in
example {n : ℕ} (a b : Fin n → ℝ) (k : ℕ) : kLevelVertices a b k =
  ((((univ : Finset (Fin n × Fin n)).filter fun ij => ij.1 ≠ ij.2).image
    fun ij => lineIntersection a b ij.1 ij.2).filter fun p => p ∈ kLevel a b k) := rfl

theorem kLevel_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ a b : Fin n → ℝ,
      Function.Injective a →
      (∀ s i j r, i ≠ j → i ≠ r → j ≠ r →
        lineValue a b i s = lineValue a b j s → lineValue a b i s ≠ lineValue a b r s) →
      ∀ k : ℕ, 2 * k + 1 ≤ n →
      ((kLevelVertices a b k).card : ℝ) ≤ C * n * ((k + 1 : ℕ) : ℝ) ^ ε :=
  Proof.kLevel_upper ε hε

end Levels

section PackingTheorem

open Finset Set

namespace Sweep

variable {ι : Type*} [Fintype ι] (X : Sweep ι)

example (k : ℕ) (I : Set ℝ) (i : ι) : ActiveOn X k I i =
  (∃ s t, s ∈ I ∧ t ∈ I ∧ X.Generic s ∧ X.Generic t ∧
    i ∈ X.marked k s ∧ i ∉ X.marked k t) := rfl

open Classical in
example (k : ℕ) (I : Set ℝ) : activityOn X k I =
  (((univ.filter (X.ActiveOn k I)).card : ℝ) / Fintype.card ι) := rfl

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
        ∃ j, X.activityOn k (I j) ≤ Cε * (m : ℝ) ^ (-1 + ε) :=
  Proof.packing_theorem ε hε

end PackingTheorem

section Exponents

open Finset Filter Topology

example {N : ℕ} (C : Sweep (Fin N)) : Sweep.PaperGeneric C =
  (∀ i j a b : Fin N, i < j → a < b →
    (C.y j - C.y i) / (C.x j - C.x i) =
      (C.y b - C.y a) / (C.x b - C.x a) → i = a ∧ j = b) := rfl

example {N : ℕ} (C : Sweep (Fin N)) (S : Finset ℝ) (k : ℕ)
    (u v : ℝ) (i : Fin N) : Sweep.SampleActive C S k u v i =
  (∃ s ∈ S, ∃ r ∈ S, u ≤ s ∧ s ≤ v ∧ u ≤ r ∧ r ≤ v ∧
    i ∈ C.marked k s ∧ i ∉ C.marked k r) := rfl

open Classical in
example {N : ℕ} (C : Sweep (Fin N))
    (S : Finset ℝ) (k : ℕ) (u v : ℝ) : Sweep.sampleActivity C S k u v =
  ((univ.filter fun i => C.SampleActive S k u v i).card) := rfl

example (m : ℕ) : PaperAValues m =
  ({a : ℝ | 0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m)
    (S : Finset ℝ),
    C.PaperGeneric ∧ 1 ≤ k ∧ k < N ∧
    (∀ s ∈ S, C.Generic s) ∧
    (∀ t, I.u t ∈ S ∧ I.v t ∈ S) ∧
    ∀ t, a * N ≤ C.sampleActivity S k (I.u t) (I.v t)}) := rfl

example (m : ℕ) : PaperA m = sSup (PaperAValues m) := rfl

example (m : ℕ) : PaperPsiValues m =
  ({a : ℝ | 0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m)
    (S : Finset ℝ),
    C.PaperGeneric ∧ 1 ≤ k ∧ k < N ∧
    (∀ s ∈ S, C.Generic s) ∧
    (∀ t, I.u t ∈ S ∧ I.v t ∈ S) ∧
    ∀ t, a * N ≤ ((C.marked k (I.u t)) \ (C.marked k (I.v t))).card}) := rfl

example (m : ℕ) : PaperPsi m = sSup (PaperPsiValues m) := rfl

example : paperExponent =
  (sSup ((fun l : ℕ => -Real.log (PaperA l) / Real.log l) '' {l | 2 ≤ l})) := rfl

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
            Cq * ((C.sampleActivity (univ.image s) k (s i) (s j) : ℝ) / N) ^ q) :=
  Proof.paper_lemma2_1

theorem paper_lemma2_2 {q : ℝ} (hq : 1 / paperExponent < q) :
    ∃ Cq : ℝ, 0 < Cq ∧
      ∀ {N n l : ℕ} (C : Sweep (Fin N)), C.PaperGeneric →
      ∀ k : ℕ, 1 ≤ k → k < N →
      ∀ s : Fin n → ℝ, StrictMono s → (∀ t, C.Generic (s t)) →
      ∀ {i j : Fin n} (J : SIntervals n l), i ≤ j → TSys.Inside J i j →
      ∀ bbar : ℝ, (∀ t, (C.sampleActivity (univ.image s) k (s (J.t₀ t)) (s (J.t₁ t)) : ℝ) / N ≤ bbar) →
      ∑ t, ((C.sampleActivity (univ.image s) k (s (J.t₀ t)) (s (J.t₁ t)) : ℝ) / N) ^ q ≤
        Cq * ((C.sampleActivity (univ.image s) k (s i) (s j) : ℝ) / N) *
          max (((C.marked k (s i) \ C.marked k (s j)).card : ℝ) / N) bbar ^ (q - 1) :=
  Proof.paper_lemma2_2 hq

theorem PaperA_eq_A {m : ℕ} (hm : 1 ≤ m) : PaperA m = A m :=
  Proof.PaperA_eq_A hm

theorem PaperPsi_eq_Dfun {m : ℕ} (hm : 1 ≤ m) : PaperPsi m = Dfun m :=
  Proof.PaperPsi_eq_Dfun hm

theorem paperExponent_eq_dExp : paperExponent = dExp :=
  Proof.paperExponent_eq_dExp

theorem paperExponent_eq_one : paperExponent = 1 :=
  Proof.paperExponent_eq_one

end Exponents

section Selection

open Finset Real Filter Flags Segments SlopeTree TreeInput

theorem paper_windows :
    ∃ (Nf : ℕ → ℕ) (F : ∀ m, FlagSetup (Nf m)),
      (∀ᶠ m : ℕ in atTop, (F m).m = m ∧ Nf m = m ^ 10 ∧
        PairGeneric (F m).x (F m).y ∧ (∀ i, 0 < (F m).x i ∧ (F m).x i < 1) ∧
        (∀ j ≤ (F m).T, 0 < (F m).σ j ∧ (F m).σ j < 1) ∧ (F m).toStepSys.FullSweep) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
        (m : ℝ) ^ (-(dExp + ε)) ≤ (F m).b ∧ (F m).b ≤ (m : ℝ) ^ (-(dExp - ε))) :=
  Proof.paper_windows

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
              ∀ o < K, SegmentSelectionProperties (M m) ⟨lam0, α, γ, r - 1, K, B, g, Λ, o⟩ :=
  Proof.paper_segments hd Nf F hF hw

end Selection

section Subdivision

open Flags SlopeTree Process Prop3_8

example {N : ℕ} (F : FlagSetup N) {θ : ℝ} (h : RootOK F θ) :
    Set.Icc (0 : ℝ) 1 ⊆ Set.Ico θ (θ + 2) :=
  fun _ hx => ⟨h.1.trans hx.1, hx.2.trans_lt h.2.1⟩

example {X C : Type*} [Fintype X] [DecidableEq X] [DecidableEq C] [Nonempty X]
    (T : Rectangles.Tree X C) {D : ℝ} {j : ℕ} {x : X} (h : T.IsTip D j x) :
    let p := T.cen D j (T.cell j x)
    T.cell j p = T.cell j x ∧
      ∀ q, T.cell j q = T.cell j x → T.mass (j + 1) q ≤ T.mass (j + 1) p := by
  rw [T.cen_of_isTip h]
  exact ⟨(T.ctrOf_spec j x).1, (T.ctrOf_spec j x).2.1⟩

example {X C : Type*} [Fintype X] [DecidableEq X] [DecidableEq C] [Nonempty X]
    (T : Rectangles.Tree X C) {D : ℝ} {j : ℕ} {a : C} (h : T.NonTermHeavy D j a) :
    ∃ y, T.cell j y = a ∧ T.Heavy D (j + 1) y ∧
      T.cen D j a = T.cen D (j + 1) (T.cell (j + 1) y) := by
  obtain ⟨y, hy, hc, hH⟩ := T.heavyChild_spec h
  exact ⟨y, hy, hH, by rw [hc, T.cen_step h]⟩

example {N : ℕ} {Φ C : Type} [Fintype Φ] [DecidableEq C]
    {π : Proc N Φ C} (hπ : π.Hyp) (l : ℕ) (g : Φ) (ho : Proc.Over hπ l g) :
    let h := π.hist l g
    let c := π.cOf l g
    let v := π.vOf l g
    let j := Proc.leafDepth hπ l g - 1
    let p := π.P g
    let a := π.cellAt l h c v j p
    let w := rootW h / 2 ^ j
    let b := π.rootH h c / 2 ^ j
    (π.recOf l g).lab = Lab.heavy
      (π.centre (π.RecF l) l h c v p (Proc.good_of_flag hπ l g))
      (decide (π.κ * w < |π.x p - (π.rootX l h + ((a.1 : ℝ) + 1 / 2) * w)|))
      (decide (π.κ * b < |π.sy c p - (π.rootY l h c v + ((a.2 : ℝ) + 1 / 2) * b)|)) := by
  rw [Proc.recOf_over hπ l g ho]
  rfl

example (F : HorizontalSlopeFamily) (C A : ℝ) (hA : 1 ≤ A) (κ : ℝ)
    (B : ℕ) (δ : ℝ) (R K m : ℕ) (o : Fin K) :
    ((paperSubdivision F C A hA κ B δ R K m).subdivisions o).params =
      ⟨A, C, ⌈Real.logb 2 A⌉₊ + 2, δ * K, R, 0, κ, 0⟩ := rfl

example (Q : HorizontalSubdivisionFamily) :
    Q.H = (∑ o, tailMean fun t : Tail (Q.subdivisions o).length =>
      ((Q.subdivisions o).withTail t).conditionalH) / Q.K := rfl

end Subdivision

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
      0 < Q.WStar ∧ (1 - dExp) * F.g0 / 2 * Q.WStar ≤ Q.H :=
  Proof.paper_prop3_6 hd F hF ζ hζ0 hζ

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
      0 < Q.WStar ∧ Q.H ≤ ζ * Q.WStar :=
  Proof.paper_prop3_7 hd F hF ζ hζ0 hζ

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
      0 < Q.WStar ∧ (1 - dExp) * F.g0 / 2 * Q.WStar ≤ Q.H ∧ Q.H ≤ ζ * Q.WStar :=
  Proof.paper_horizontal_estimates hd F hF ζ hζ0 hζ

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
      ((1 + dExp) / 2 - dExp - ε) * (M m).L2 ≤ (M m).stoppingConditionalEntropy :=
  Proof.paper_cor4_3 hd M hm hN hw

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
            a + 4 * Prop7_1.nu α g * K ≤ -Real.logb 2 (Covariance.mass σ (Prop7_1.Rset x y S n A j f)) :=
  Proof.paper_incidence hα0 hα1 hγ0 hγ1 hr₀ hg0 hg1 hκ0 hκ1 hA hΛ hε

end Incidence

end Halving
