module

public import Halving.Prop3_8.Horizontal
public import Halving.Prop3_8.Depth
public import Halving.Process.TailInvariance

@[expose] public section

noncomputable section

open Classical MeasureTheory

namespace Halving
namespace Prop3_8

open Finset Process SlopeTree TreeInput Packing

private abbrev LabCode := ℕ × ℕ × ℤ × ℤ × Bool × Bool

private def encLab {N : ℕ} : Lab N → LabCode
  | .none => (0, 0, 0, 0, false, false)
  | .leaf j V => (1, j, V.1, V.2, false, false)
  | .heavy ctr fx fy => (2, ctr.1, 0, 0, fx, fy)
  | .single => (3, 0, 0, 0, false, false)

private theorem encLab_inj {N : ℕ} {a b : Lab N} (h : encLab a = encLab b) : a = b := by
  cases a <;> cases b <;> simp only [encLab, Prod.mk.injEq] at h
  · rfl
  · omega
  · omega
  · omega
  · omega
  · rcases h with ⟨_, hj, h1, h2, _, _⟩
    subst hj
    congr 1
    exact Prod.ext h1 h2
  · omega
  · omega
  · omega
  · omega
  · rcases h with ⟨_, hc, _, _, hfx, hfy⟩
    subst hfx hfy
    congr 1
    exact Fin.ext hc
  · omega
  · omega
  · omega
  · omega
  · rfl

private abbrev Disc (N : ℕ) := ℤ × Bool × LabCode × (Fin N → Bool)

private def encDisc {N : ℕ} (r : SegRec N) : Disc N :=
  (r.v, r.sel, encLab r.lab, fun q => decide (q ∈ r.U))

private theorem encDisc_eq {N : ℕ} {r₁ r₂ : SegRec N}
    (hv : r₁.v = r₂.v) (hs : r₁.sel = r₂.sel) (hl : r₁.lab = r₂.lab) (hU : r₁.U = r₂.U) :
    encDisc r₁ = encDisc r₂ := by
  unfold encDisc
  rw [hv, hs, hl, hU]

private theorem segRec_mk_congr {N : ℕ} {v₁ v₂ : ℤ} {s₁ s₂ : Bool} {l₁ l₂ : Lab N}
    {U₁ U₂ : Finset (Fin N)} {X₁ X₂ : ℝ × ℝ}
    (hv : v₁ = v₂) (hs : s₁ = s₂) (hl : l₁ = l₂) (hU : U₁ = U₂) (hX : X₁ = X₂) :
    SegRec.mk v₁ s₁ l₁ U₁ X₁ = SegRec.mk v₂ s₂ l₂ U₂ X₂ := by
  subst hv hs hl hU hX
  rfl

private theorem segRec_eq_iff {N : ℕ} (r₁ r₂ : SegRec N) :
    r₁ = r₂ ↔ encDisc r₁ = encDisc r₂ ∧ r₁.X = r₂.X := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hd, hX⟩
    rcases r₁ with ⟨v₁, s₁, l₁, U₁, X₁⟩
    rcases r₂ with ⟨v₂, s₂, l₂, U₂, X₂⟩
    simp only [encDisc, Prod.mk.injEq] at hd hX
    rcases hd with ⟨hv, hs, hl, hU⟩
    subst hv hs hX
    have hl' : l₁ = l₂ := encLab_inj hl
    subst hl'
    have hU' : U₁ = U₂ := by
      ext q
      exact decide_eq_decide.1 (congrFun hU q)
    subst hU'
    rfl

private def HasCountableFibers {α β : Type*} [MeasurableSpace α] (f : α → β) : Prop :=
  ∃ S : Set β, S.Countable ∧ (∀ x, f x ∈ S) ∧ ∀ y ∈ S, MeasurableSet (f ⁻¹' {y})

private theorem hasCountableFibers_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    {f : α → β} (hf : Measurable f) : HasCountableFibers f :=
  ⟨Set.univ, Set.countable_univ, fun _ => trivial, fun y _ => hf (measurableSet_singleton y)⟩

private theorem HasCountableFibers.prodMk {α β₁ β₂ : Type*} [MeasurableSpace α]
    {f₁ : α → β₁} {f₂ : α → β₂} (h₁ : HasCountableFibers f₁) (h₂ : HasCountableFibers f₂) :
    HasCountableFibers fun x => (f₁ x, f₂ x) := by
  obtain ⟨S₁, hc₁, hm₁, hms₁⟩ := h₁
  obtain ⟨S₂, hc₂, hm₂, hms₂⟩ := h₂
  refine ⟨S₁ ×ˢ S₂, hc₁.prod hc₂, fun x => ⟨hm₁ x, hm₂ x⟩, fun ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ => ?_⟩
  have heq : (fun x => (f₁ x, f₂ x)) ⁻¹' {(y₁, y₂)} = f₁ ⁻¹' {y₁} ∩ f₂ ⁻¹' {y₂} := by
    ext x
    simp
  rw [heq]
  exact (hms₁ y₁ hy₁).inter (hms₂ y₂ hy₂)

private theorem HasCountableFibers.comp_inj {α β γ : Type*} [MeasurableSpace α]
    {f : α → β} (hf : HasCountableFibers f) {e : β → γ} (he : Function.Injective e) :
    HasCountableFibers fun x => e (f x) := by
  obtain ⟨S, hc, hm, hms⟩ := hf
  refine ⟨e '' S, hc.image e, fun x => ⟨f x, hm x, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hpre : (fun x => e (f x)) ⁻¹' {e y} = f ⁻¹' {y} := by
    ext x
    simp [he.eq_iff]
  rw [hpre]
  exact hms y hy

private theorem hasCountableFibers_pi_fin {α β : Type*} [MeasurableSpace α] :
    ∀ {k : ℕ} {f : Fin k → α → β}, (∀ i, HasCountableFibers (f i)) →
      HasCountableFibers fun x (i : Fin k) => f i x
  | 0, f, _ => by
    refine ⟨{Fin.elim0}, Set.countable_singleton _, fun x => ?_, fun y hy => ?_⟩
    · simp only [Set.mem_singleton_iff]
      funext i
      exact Fin.elim0 i
    · simp only [Set.mem_singleton_iff] at hy
      subst hy
      have hpre : (fun x (i : Fin 0) => f i x) ⁻¹' {Fin.elim0} = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        funext i
        exact Fin.elim0 i
      rw [hpre]
      exact MeasurableSet.univ
  | k + 1, f, hf => by
    have h0 : HasCountableFibers (f 0) := hf 0
    have ht : HasCountableFibers fun x (i : Fin k) => f i.succ x :=
      hasCountableFibers_pi_fin fun i => hf i.succ
    have hpair := h0.prodMk ht
    let e : β × (Fin k → β) → (Fin (k + 1) → β) := fun p => Fin.cons p.1 p.2
    have he : Function.Injective e := by
      intro ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ h
      have h0' : a₁ = a₂ := congrFun h 0
      have ht' : g₁ = g₂ := funext fun i => congrFun h i.succ
      exact Prod.ext h0' ht'
    have hcomp := hpair.comp_inj he
    have heq : (fun x => e (f 0 x, fun i : Fin k => f i.succ x)) = fun x (i : Fin (k + 1)) => f i x := by
      funext x i
      exact Fin.cases rfl (fun _ => rfl) i
    rwa [heq] at hcomp

private theorem hasCountableFibers_pi {α ι β : Type*} [MeasurableSpace α] [Fintype ι]
    {f : ι → α → β} (hf : ∀ i, HasCountableFibers (f i)) :
    HasCountableFibers fun x (i : ι) => f i x := by
  let eqv := Fintype.equivFin ι
  have hfin := hasCountableFibers_pi_fin fun i : Fin (Fintype.card ι) => hf (eqv.symm i)
  let e : (Fin (Fintype.card ι) → β) → (ι → β) := fun g j => g (eqv j)
  have he : Function.Injective e := by
    intro g₁ g₂ h
    funext i
    simpa [e] using congrFun h (eqv.symm i)
  have hcomp := hfin.comp_inj he
  have heq : (fun x => e (fun i => f (eqv.symm i) x)) = fun x j => f j x := by
    funext x j
    simp [e]
  rwa [heq] at hcomp

private theorem HasCountableFibers.measurable_of_factors {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] {f : α → β} (hf : HasCountableFibers f) {g : α → γ}
    (hfg : ∀ x y, f x = f y → g x = g y) : Measurable g := by
  obtain ⟨S, hc, hm, hms⟩ := hf
  intro s _
  have heq : g ⁻¹' s = ⋃ y ∈ S ∩ f '' (g ⁻¹' s), f ⁻¹' {y} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨f x, ⟨hm x, x, hx, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨_, z, hz, hzy⟩, hxy⟩
      rw [← hfg z x (hzy.trans hxy.symm)]
      exact hz
  rw [heq]
  exact MeasurableSet.biUnion (hc.mono Set.inter_subset_left) fun y hy => hms y hy.1

private theorem measurable_piecewise_countable {α ι γ : Type*} [MeasurableSpace α]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] [MeasurableSpace γ]
    {m : α → ι} (hm : Measurable m) {F : ι → α → γ} (hF : ∀ i, Measurable (F i)) :
    Measurable fun x => F (m x) x := by
  intro s hs
  have heq : (fun x => F (m x) x) ⁻¹' s = ⋃ i : ι, (m ⁻¹' {i} ∩ F i ⁻¹' s) := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun i => (hm (measurableSet_singleton i)).inter (hF i hs)

private theorem measurable_decide {α : Type*} [MeasurableSpace α] {P : α → Prop}
    {d : DecidablePred P} (hP : MeasurableSet {x | P x}) :
    Measurable fun x => @decide (P x) (d x) := by
  intro s _
  have heq : (fun x => @decide (P x) (d x)) ⁻¹' s =
      (if true ∈ s then {x | P x} else ∅) ∪ (if false ∈ s then {x | P x}ᶜ else ∅) := by
    ext x
    by_cases hx : P x <;> simp [hx]
  rw [heq]
  apply MeasurableSet.union
  · split_ifs
    · exact hP
    · exact MeasurableSet.empty
  · split_ifs
    · exact hP.compl
    · exact MeasurableSet.empty

private theorem measurable_fract : Measurable (Int.fract : ℝ → ℝ) :=
  measurable_id.sub ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp Int.measurable_floor)

private theorem hcell_eq_get {N : ℕ} (xs : List (SegRec N)) {l : ℕ} (hl : xs.length = l + 1) :
    hcell xs = (xs.get ⟨l, by omega⟩).X := by
  unfold hcell
  have hne : xs ≠ [] := by intro h; simp [h] at hl
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  simp [List.get_eq_getElem, hl]

private theorem mem_Usp_iff_get {N : ℕ} (xs : List (SegRec N)) (q : Fin N) :
    q ∈ Usp xs ↔ ∀ i : Fin xs.length, q ∈ (xs.get i).U := by
  induction xs with
  | nil => simp [Usp]
  | cons r rs ih =>
    simp only [Usp, mem_inter, ih]
    constructor
    · rintro ⟨hr, hrs⟩ ⟨i, hi⟩
      cases i with
      | zero => exact hr
      | succ j => exact hrs ⟨j, Nat.lt_of_succ_lt_succ hi⟩
    · intro h
      exact ⟨h ⟨0, Nat.succ_pos _⟩, fun j => h ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩⟩

private theorem list_eq_iff_get {N : ℕ} (xs ys : List (SegRec N)) {l : ℕ}
    (hx : xs.length = l) (hy : ys.length = l) :
    xs = ys ↔ ∀ k : Fin l,
      encDisc (xs.get ⟨k.1, by omega⟩) = encDisc (ys.get ⟨k.1, by omega⟩) ∧
      (xs.get ⟨k.1, by omega⟩).X = (ys.get ⟨k.1, by omega⟩).X := by
  constructor
  · rintro rfl k
    exact ⟨rfl, rfl⟩
  · intro h
    refine List.ext_get (hx.trans hy.symm) fun i hi1 hi2 => ?_
    exact (segRec_eq_iff _ _).2 (h ⟨i, by omega⟩)

private theorem tree_ext {X : Type*} [Fintype X] [DecidableEq X] {C : Type*} [DecidableEq C]
    {T₁ T₂ : Rectangles.Tree X C} (hσ : T₁.σ = T₂.σ) (hc : T₁.cell = T₂.cell) : T₁ = T₂ := by
  cases T₁
  cases T₂
  simp only at hσ hc
  subst hσ hc
  rfl

private theorem tree_eq_of_eq {N : ℕ} {S₁ S₂ : Finset (Fin N)} (hS : S₁ = S₂)
    (T₁ : Rectangles.Tree {q // q ∈ S₁} (ℤ × ℤ))
    (T₂ : Rectangles.Tree {q // q ∈ S₂} (ℤ × ℤ))
    (K : ℕ) (D : ℝ) (p : Fin N) (hp₁ : p ∈ S₁) (hp₂ : p ∈ S₂)
    (hσ : ∀ q (hq₁ : q ∈ S₁) (hq₂ : q ∈ S₂), T₁.σ ⟨q, hq₁⟩ = T₂.σ ⟨q, hq₂⟩)
    (hcell : ∀ j ≤ K + 1, ∀ q (hq₁ : q ∈ S₁) (hq₂ : q ∈ S₂),
      T₁.cell j ⟨q, hq₁⟩ = T₂.cell j ⟨q, hq₂⟩)
    (hsing : ∀ x, (T₁.node K x).card ≤ 1) :
    T₁.leafLevel D ⟨p, hp₁⟩ = T₂.leafLevel D ⟨p, hp₂⟩ ∧
    T₁.leafLevel D ⟨p, hp₁⟩ ≤ K ∧
    (∀ j ≤ K, T₁.mass j ⟨p, hp₁⟩ = T₂.mass j ⟨p, hp₂⟩) ∧
    (∀ j ≤ K,
      (letI : Nonempty {q // q ∈ S₁} := ⟨⟨p, hp₁⟩⟩
       letI : Nonempty {q // q ∈ S₂} := ⟨⟨p, hp₂⟩⟩
       (T₁.cen D j (T₁.cell j ⟨p, hp₁⟩)).1 = (T₂.cen D j (T₂.cell j ⟨p, hp₂⟩)).1)) ∧
    (∀ j ≤ K,
      (∑ q ∈ univ.filter (fun q => T₁.cell j q = T₁.cell j ⟨p, hp₁⟩ ∧
          (T₁.cell (j + 1) q).1 = (T₁.cell (j + 1) ⟨p, hp₁⟩).1), T₁.σ q) =
      (∑ q ∈ univ.filter (fun q => T₂.cell j q = T₂.cell j ⟨p, hp₂⟩ ∧
          (T₂.cell (j + 1) q).1 = (T₂.cell (j + 1) ⟨p, hp₂⟩).1), T₂.σ q)) := by
  subst hS
  have hσ' : T₁.σ = T₂.σ := funext fun q => hσ q.1 q.2 q.2
  have hcell' : ∀ j ≤ K + 1, T₁.cell j = T₂.cell j :=
    fun j hj => funext fun q => hcell j hj q.1 q.2 q.2
  have : Nonempty {q // q ∈ S₁} := ⟨⟨p, hp₁⟩⟩
  obtain ⟨_, hleaf, hmass, hcen⟩ := Rectangles.Tree.congr_up_to T₁ T₂ K D hσ' hcell' hsing
  refine ⟨(hleaf ⟨p, hp₁⟩).1, (hleaf ⟨p, hp₁⟩).2, fun j hj => hmass j hj ⟨p, hp₁⟩,
    fun j hj => ?_, fun j hj => ?_⟩
  · simp only [hcell' j (by omega), hcen j hj]
  · simp only [hcell' j (by omega), hcell' (j + 1) (by omega), hσ']

private theorem tree_congr_all {N : ℕ} {S₁ S₂ : Finset (Fin N)} (hS : S₁ = S₂)
    (T₁ : Rectangles.Tree {q // q ∈ S₁} (ℤ × ℤ))
    (T₂ : Rectangles.Tree {q // q ∈ S₂} (ℤ × ℤ))
    (D : ℝ) (p : Fin N) (hp₁ : p ∈ S₁) (hp₂ : p ∈ S₂)
    (hσ : ∀ q (hq₁ : q ∈ S₁) (hq₂ : q ∈ S₂), T₁.σ ⟨q, hq₁⟩ = T₂.σ ⟨q, hq₂⟩)
    (hcell : ∀ j q (hq₁ : q ∈ S₁) (hq₂ : q ∈ S₂), T₁.cell j ⟨q, hq₁⟩ = T₂.cell j ⟨q, hq₂⟩) :
    T₁.leafLevel D ⟨p, hp₁⟩ = T₂.leafLevel D ⟨p, hp₂⟩ ∧
    T₁.mass (T₁.leafLevel D ⟨p, hp₁⟩) ⟨p, hp₁⟩ = T₂.mass (T₂.leafLevel D ⟨p, hp₂⟩) ⟨p, hp₂⟩ ∧
    ∀ j,
      (∑ q ∈ univ.filter (fun q => T₁.cell j q = T₁.cell j ⟨p, hp₁⟩ ∧
          (T₁.cell (j + 1) q).1 = (T₁.cell (j + 1) ⟨p, hp₁⟩).1), T₁.σ q) /
        T₁.mass j ⟨p, hp₁⟩ =
      (∑ q ∈ univ.filter (fun q => T₂.cell j q = T₂.cell j ⟨p, hp₂⟩ ∧
          (T₂.cell (j + 1) q).1 = (T₂.cell (j + 1) ⟨p, hp₂⟩).1), T₂.σ q) /
        T₂.mass j ⟨p, hp₂⟩ := by
  subst hS
  have hT : T₁ = T₂ := tree_ext (funext fun q => hσ q.1 q.2 q.2)
    (funext fun j => funext fun q => hcell j q.1 q.2 q.2)
  subst hT
  exact ⟨rfl, rfl, fun _ => rfl⟩

private theorem node_card_le_one_of_sep (M : TreeModel) (σ : SegPar)
    (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (hb0 : 1 ≤ π.b0)
    {ND : ℕ} (hND : ∀ p q : Fin M.N, p ≠ q → (2 : ℝ) ≤ 2 ^ ND * |M.F.x p - M.F.x q|)
    (l : ℕ) (p : Fin M.N) (c₀ c : ℕ × ℤ) (v : ℤ)
    (hg : π.Good (c₀, π.RecF l p c₀) c v p) :
    ∀ x, ((π.tree (π.RecF l) l (c₀, π.RecF l p c₀) c v p hg).node ND x).card ≤ 1 := by
  intro x
  obtain ⟨hx, -⟩ := fields_A π hI
  have hρ0 : 0 < hρ (c₀, π.RecF l p c₀) := hg.2.1
  have hρ1 : hρ (c₀, π.RecF l p c₀) ≤ 1 := (hcell_snd_mem π hb0 l p c₀).2
  have hW : rootW (c₀, π.RecF l p c₀) = 2 * hρ (c₀, π.RecF l p c₀) := rfl
  have hw : 0 < rootW (c₀, π.RecF l p c₀) := by rw [hW]; linarith
  rw [Finset.card_le_one]
  intro a ha b hb'
  rw [Rectangles.Tree.mem_node] at ha hb'
  have hab := ha.trans hb'.symm
  have h1 : ⌊(2 : ℝ) ^ ND * (π.x a.1 - π.rootX l (c₀, π.RecF l p c₀)) / rootW (c₀, π.RecF l p c₀)⌋ =
      ⌊(2 : ℝ) ^ ND * (π.x b.1 - π.rootX l (c₀, π.RecF l p c₀)) / rootW (c₀, π.RecF l p c₀)⌋ :=
    congrArg Prod.fst hab
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  have e : (2 : ℝ) ^ ND * (π.x a.1 - π.rootX l (c₀, π.RecF l p c₀)) / rootW (c₀, π.RecF l p c₀) -
      (2 : ℝ) ^ ND * (π.x b.1 - π.rootX l (c₀, π.RecF l p c₀)) / rootW (c₀, π.RecF l p c₀) =
      (2 : ℝ) ^ ND * (π.x a.1 - π.x b.1) / rootW (c₀, π.RecF l p c₀) := by ring
  rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ND), abs_of_pos hw,
    div_lt_one hw, hW] at h2
  by_contra hne
  have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
  have h3 := hND a.1 b.1 hne'
  rw [← hx] at h3
  linarith

private abbrev Feat (N : ℕ) (Φ : Type) (B : ℕ) :=
  ℤ × (Fin N → Bool) × (Fin N → Bool) × Bool × (Φ → Bool) ×
  (Fin B → Fin N → ℤ × ℤ) × (Fin B → Fin N → Bool) × (Fin B → Fin N → Bool)

private def stepFeatOf {M : TreeModel} (π : Proc M.N M.Φ (ℕ × ℤ)) (B l : ℕ)
    (p : Fin M.N) (c₀ c : ℕ × ℤ) : Feat M.N M.Φ B :=
  let h := (c₀, π.RecF l p c₀)
  let v := π.vIdx (hρ h) c p
  (v,
   fun q => decide (q ∈ π.strip (hρ h) c v),
   fun q => decide (q ∈ π.locSet h c v),
   decide (π.Good h c v p),
   fun g => decide (g ∈ π.atomW (π.RecF l) l h c v),
   fun j q => π.cellAt l h c v j.1 q,
   fun j q => π.farX l h c v j.1 q,
   fun j q => π.farY l h c v j.1 q)

private def stepModeOf {M : TreeModel} (π : Proc M.N M.Φ (ℕ × ℤ)) (l : ℕ)
    (p : Fin M.N) (c₀ c : ℕ × ℤ) : Bool × ℕ × ℤ :=
  let h := (c₀, π.RecF l p c₀)
  let v := π.vIdx (hρ h) c p
  if π.sel (l + 1) p c = true then
    if hg : π.Good h c v p then
      if π.Reg (π.RecF l) l h c v p hg then
        (true, π.lvl (π.RecF l) l h c v p hg + π.b0,
          (π.cellAt l h c v (π.lvl (π.RecF l) l h c v p hg + π.b0) p).1)
      else (false, 0, 0)
    else (false, 0, 0)
  else (false, 0, 0)

private theorem stepRec_X_eq_stepModeOf {M : TreeModel} (π : Proc M.N M.Φ (ℕ × ℤ)) (l : ℕ)
    (p : Fin M.N) (c₀ c : ℕ × ℤ) :
    (π.stepRec l (π.RecF l) (c₀, π.RecF l p c₀) p c).X =
      let m := stepModeOf π l p c₀ c
      if m.1 then
        (π.rootX l (c₀, π.RecF l p c₀) +
            (m.2.2 : ℝ) * (rootW (c₀, π.RecF l p c₀) / 2 ^ m.2.1),
         rootW (c₀, π.RecF l p c₀) / 2 ^ m.2.1)
      else hcell (π.RecF l p c₀) := by
  dsimp only [Proc.stepRec, stepModeOf]
  by_cases hsel : π.sel (l + 1) p c = true
  · rw [ite_eq_left hsel, ite_eq_left hsel]
    by_cases hg : π.Good (c₀, π.RecF l p c₀) c (π.vIdx (hρ (c₀, π.RecF l p c₀)) c p) p
    · rw [dite_eq_left hg, dite_eq_left hg]
      unfold Proc.selRec
      by_cases hr : π.Reg (π.RecF l) l (c₀, π.RecF l p c₀) c
          (π.vIdx (hρ (c₀, π.RecF l p c₀)) c p) p hg
      · rw [ite_eq_left hr, ite_eq_left hr]
        rfl
      · rw [ite_eq_right hr, ite_eq_right hr]
        rfl
    · rw [dite_eq_right hg, dite_eq_right hg]
      rfl
  · rw [ite_eq_right hsel, ite_eq_right hsel]
    rfl

private def tailProc (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (ω : Choices.Draw n Pa.nR Pa.J) (t : Tail n) : Proc M.N M.Φ (ℕ × ℤ) :=
  fam M σ { Pa with tail := fun l => if h : l < n then t ⟨l, h⟩ else 0 } n ω

private theorem tailProc_toInput (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (ω : Choices.Draw n Pa.nR Pa.J) (t : Tail n) :
    (tailProc M σ Pa n ω t).toInput = treeInput M σ := rfl

private theorem tailProc_b0 (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (ω : Choices.Draw n Pa.nR Pa.J) (t : Tail n) :
    (tailProc M σ Pa n ω t).b0 = Pa.b0 := rfl

private theorem tailProc_Cc (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (ω : Choices.Draw n Pa.nR Pa.J) (t : Tail n) :
    (tailProc M σ Pa n ω t).Cc = Pa.Cc := rfl

private theorem tailProc_scale (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (ω : Choices.Draw n Pa.nR Pa.J) (t : Tail n) (l : ℕ) (h : (ℕ × ℤ) × List (SegRec M.N)) :
    (tailProc M σ Pa n ω t).scale l h = Rectangles.Dh Pa.δK (Choices.scl n ω.1 l).1 := rfl

private def discAt (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (ω : Choices.Draw n Pa.nR Pa.J) (l : ℕ) (p : Fin M.N) (c : ℕ × ℤ) (k : Fin l)
    (t : Tail n) : Disc M.N :=
  encDisc (((tailProc M σ Pa n ω t).RecF l p c).get
    ⟨k.1, by rw [(tailProc M σ Pa n ω t).length_RecF]; exact k.2⟩)

private def xAt (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (ω : Choices.Draw n Pa.nR Pa.J) (l : ℕ) (p : Fin M.N) (c : ℕ × ℤ) (k : Fin l)
    (t : Tail n) : ℝ × ℝ :=
  (((tailProc M σ Pa n ω t).RecF l p c).get
    ⟨k.1, by rw [(tailProc M σ Pa n ω t).length_RecF]; exact k.2⟩).X

private theorem measurable_hcell_of_ih (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (ω : Choices.Draw n Pa.nR Pa.J) (l : ℕ) (p : Fin M.N) (c : ℕ × ℤ)
    (hx : ∀ k : Fin l, Measurable (xAt M σ Pa n ω l p c k)) :
    Measurable fun t : Tail n => hcell ((tailProc M σ Pa n ω t).RecF l p c) := by
  cases l with
  | zero =>
    simp [Proc.RecF_zero, hcell_nil]
  | succ l' =>
    have heq : (fun t : Tail n => hcell ((tailProc M σ Pa n ω t).RecF (l' + 1) p c)) =
        xAt M σ Pa n ω (l' + 1) p c ⟨l', Nat.lt_succ_self l'⟩ := by
      funext t
      exact hcell_eq_get _ ((tailProc M σ Pa n ω t).length_RecF (l' + 1) p c)
    rw [heq]
    exact hx ⟨l', Nat.lt_succ_self l'⟩

private theorem measurable_tail_coord (n : ℕ) (l : ℕ) (c : Fin 2) :
    Measurable fun t : Tail n => (if h : l < n then t ⟨l, h⟩ else 0) c := by
  by_cases h : l < n
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply c).comp (measurable_pi_apply (⟨l, h⟩ : Fin n))
  · simp only [dite_eq_right h]
    exact measurable_const

private theorem hasCountableFibers_stepFeatOf (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (ω : Choices.Draw n Pa.nR Pa.J) (B l : ℕ) (p : Fin M.N) (c₀ c : ℕ × ℤ)
    (ih : ∀ (p' : Fin M.N) (c' : ℕ × ℤ),
      (∀ k : Fin l, Measurable (discAt M σ Pa n ω l p' c' k)) ∧
      (∀ k : Fin l, Measurable (xAt M σ Pa n ω l p' c' k))) :
    HasCountableFibers fun t : Tail n => stepFeatOf (tailProc M σ Pa n ω t) B l p c₀ c := by
  have hhcell : Measurable fun t : Tail n => hcell ((tailProc M σ Pa n ω t).RecF l p c₀) :=
    measurable_hcell_of_ih M σ Pa n ω l p c₀ (ih p c₀).2
  have hhx0 : Measurable fun t : Tail n => hx0 (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) :=
    measurable_fst.comp hhcell
  have hhρ : Measurable fun t : Tail n => hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) :=
    measurable_snd.comp hhcell
  have hsh : Measurable fun t : Tail n =>
      (tailProc M σ Pa n ω t).sh (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c := by
    change Measurable fun t : Tail n => Pa.A * (treeInput M σ).wc c * hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)
    exact measurable_const.mul hhρ
  have hvIdx : ∀ q : Fin M.N, Measurable fun t : Tail n =>
      (tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c q := by
    intro q
    change Measurable fun t : Tail n =>
      ⌊((treeInput M σ).y q - (treeInput M σ).sc c * (treeInput M σ).x q) /
        (tailProc M σ Pa n ω t).sh (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c⌋
    exact Int.measurable_floor.comp (measurable_const.div hsh)
  have hv : Measurable fun t : Tail n =>
      (tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p := hvIdx p
  have hvR : Measurable fun t : Tail n =>
      ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp hv
  have hstrip_set : ∀ q : Fin M.N, MeasurableSet {t : Tail n |
      q ∈ (tailProc M σ Pa n ω t).strip (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c
        ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p)} := by
    intro q
    have heq : {t : Tail n |
        q ∈ (tailProc M σ Pa n ω t).strip (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c
          ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p)} =
        {t | ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p : ℝ) *
            (tailProc M σ Pa n ω t).sh (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c ≤
            ((treeInput M σ).y q - (treeInput M σ).sc c * (treeInput M σ).x q)} ∩
        {t | ((treeInput M σ).y q - (treeInput M σ).sc c * (treeInput M σ).x q) <
            (((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p : ℝ) + 1) *
            (tailProc M σ Pa n ω t).sh (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Proc.mem_strip, Proc.sy]
      rfl
    rw [heq]
    exact (measurableSet_le (hvR.mul hsh) measurable_const).inter
      (measurableSet_lt measurable_const ((hvR.add measurable_const).mul hsh))
  have hstrip : HasCountableFibers fun t : Tail n => fun q : Fin M.N =>
      decide (q ∈ (tailProc M σ Pa n ω t).strip (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c
        ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p)) :=
    hasCountableFibers_pi fun q => hasCountableFibers_of_measurable (measurable_decide (hstrip_set q))
  have hUsp_set : ∀ q : Fin M.N, MeasurableSet {t : Tail n |
      q ∈ Usp ((tailProc M σ Pa n ω t).RecF l p c₀)} := by
    intro q
    have heq : {t : Tail n | q ∈ Usp ((tailProc M σ Pa n ω t).RecF l p c₀)} =
        ⋂ k : Fin l, {t : Tail n | (discAt M σ Pa n ω l p c₀ k t).2.2.2 q = true} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_Usp_iff_get]
      constructor
      · intro h k
        have hk := h ⟨k.1, by rw [(tailProc M σ Pa n ω t).length_RecF]; exact k.2⟩
        simpa [discAt, encDisc] using hk
      · intro h i
        have hi : i.1 < l := lt_of_lt_of_eq i.2 ((tailProc M σ Pa n ω t).length_RecF l p c₀)
        have hk := h ⟨i.1, hi⟩
        simpa [discAt, encDisc] using hk
    rw [heq]
    refine MeasurableSet.iInter fun k => ?_
    have hm : Measurable fun t : Tail n => (discAt M σ Pa n ω l p c₀ k t).2.2.2 q :=
      (measurable_pi_apply q).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        ((ih p c₀).1 k))))
    exact hm (measurableSet_singleton true)
  have hloc_set : ∀ q : Fin M.N, MeasurableSet {t : Tail n |
      q ∈ (tailProc M σ Pa n ω t).locSet (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
        ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p)} := by
    intro q
    have heq : {t : Tail n |
        q ∈ (tailProc M σ Pa n ω t).locSet (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
          ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p)} =
        {t | q ∈ Usp ((tailProc M σ Pa n ω t).RecF l p c₀)} ∩
        {t | q ∈ (tailProc M σ Pa n ω t).strip (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c
          ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p)} ∩
        {t | hx0 (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) ≤ (treeInput M σ).x q} ∩
        {t | (treeInput M σ).x q < hx0 (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) +
          hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Proc.mem_locSet]
      tauto
    rw [heq]
    exact (((hUsp_set q).inter (hstrip_set q)).inter
      (measurableSet_le hhx0 measurable_const)).inter
      (measurableSet_lt measurable_const (hhx0.add hhρ))
  have hloc : HasCountableFibers fun t : Tail n => fun q : Fin M.N =>
      decide (q ∈ (tailProc M σ Pa n ω t).locSet (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
        ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p)) :=
    hasCountableFibers_pi fun q => hasCountableFibers_of_measurable (measurable_decide (hloc_set q))
  have hgood : HasCountableFibers fun t : Tail n =>
      decide ((tailProc M σ Pa n ω t).Good (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
        ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p) p) := by
    apply hasCountableFibers_of_measurable
    apply measurable_decide
    have heq : {t : Tail n |
        (tailProc M σ Pa n ω t).Good (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
          ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p) p} =
        {t | p ∈ (tailProc M σ Pa n ω t).locSet (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
          ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p)} ∩
        {t | (0 : ℝ) < hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)} ∩
        {t | (0 : ℝ) < (tailProc M σ Pa n ω t).sh (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Proc.Good]
      tauto
    rw [heq]
    exact ((hloc_set p).inter (measurableSet_lt measurable_const hhρ)).inter
      (measurableSet_lt measurable_const hsh)
  have hatom : HasCountableFibers fun t : Tail n => fun g : M.Φ =>
      decide (g ∈ (tailProc M σ Pa n ω t).atomW ((tailProc M σ Pa n ω t).RecF l) l
        (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
        ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p)) := by
    refine hasCountableFibers_pi fun g => hasCountableFibers_of_measurable (measurable_decide ?_)
    set cg := (treeInput M σ).cell l ((treeInput M σ).S g)
    set pg := (treeInput M σ).P g
    have hrec_eq : MeasurableSet {t : Tail n |
        (tailProc M σ Pa n ω t).RecF l pg cg = (tailProc M σ Pa n ω t).RecF l p c₀} := by
      have heq : {t : Tail n |
          (tailProc M σ Pa n ω t).RecF l pg cg = (tailProc M σ Pa n ω t).RecF l p c₀} =
          ⋂ k : Fin l,
            ({t | discAt M σ Pa n ω l pg cg k t = discAt M σ Pa n ω l p c₀ k t} ∩
             {t | (xAt M σ Pa n ω l pg cg k t).1 = (xAt M σ Pa n ω l p c₀ k t).1} ∩
             {t | (xAt M σ Pa n ω l pg cg k t).2 = (xAt M σ Pa n ω l p c₀ k t).2}) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
        rw [list_eq_iff_get _ _ ((tailProc M σ Pa n ω t).length_RecF l pg cg)
          ((tailProc M σ Pa n ω t).length_RecF l p c₀)]
        constructor
        · intro h k
          obtain ⟨hd, hX⟩ := h k
          exact ⟨⟨hd, congrArg Prod.fst hX⟩, congrArg Prod.snd hX⟩
        · intro h k
          obtain ⟨⟨hd, h1⟩, h2⟩ := h k
          exact ⟨hd, Prod.ext h1 h2⟩
      rw [heq]
      refine MeasurableSet.iInter fun k => ?_
      exact ((measurableSet_eq_fun ((ih pg cg).1 k) ((ih p c₀).1 k)).inter
        (measurableSet_eq_fun (measurable_fst.comp ((ih pg cg).2 k))
          (measurable_fst.comp ((ih p c₀).2 k)))).inter
        (measurableSet_eq_fun (measurable_snd.comp ((ih pg cg).2 k))
          (measurable_snd.comp ((ih p c₀).2 k)))
    have hv_eq : MeasurableSet {t : Tail n |
        (tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c pg =
        (tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p} :=
      measurableSet_eq_fun (hvIdx pg) hv
    have heq : {t : Tail n |
        g ∈ (tailProc M σ Pa n ω t).atomW ((tailProc M σ Pa n ω t).RecF l) l
          (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
          ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p)} =
        {t | cg = c₀ ∧ (treeInput M σ).cell (l + 1) ((treeInput M σ).S g) = c ∧
          (treeInput M σ).sel (l + 1) pg c = true} ∩
        {t | (tailProc M σ Pa n ω t).RecF l pg cg = (tailProc M σ Pa n ω t).RecF l p c₀} ∩
        {t | (tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c pg =
          (tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Proc.atomW, mem_filter, mem_univ, true_and,
        Proc.histW, Prod.mk.injEq]
      change (cg = c₀ ∧ (tailProc M σ Pa n ω t).RecF l pg cg = (tailProc M σ Pa n ω t).RecF l p c₀) ∧
        (treeInput M σ).cell (l + 1) ((treeInput M σ).S g) = c ∧
        (tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c pg =
          (tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p ∧
        (treeInput M σ).sel (l + 1) pg c = true ↔ _
      tauto
    rw [heq]
    exact ((MeasurableSet.const _).inter hrec_eq).inter hv_eq
  have hfrac0 : Measurable fun t : Tail n =>
      frac Pa.J (Choices.scl n ω.2 l).1 ((if h : l < n then t ⟨l, h⟩ else 0) 0) := by
    unfold frac
    exact (measurable_const.add (measurable_fract.comp (measurable_tail_coord n l 0))).div_const _
  have hfrac1 : Measurable fun t : Tail n =>
      frac Pa.J (Choices.scl n ω.2 l).2 ((if h : l < n then t ⟨l, h⟩ else 0) 1) := by
    unfold frac
    exact (measurable_const.add (measurable_fract.comp (measurable_tail_coord n l 1))).div_const _
  have hrootX : Measurable fun t : Tail n =>
      (tailProc M σ Pa n ω t).rootX l (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) := by
    change Measurable fun t : Tail n =>
      hx0 (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) -
        frac Pa.J (Choices.scl n ω.2 l).1 ((if h : l < n then t ⟨l, h⟩ else 0) 0) *
          hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)
    exact hhx0.sub (hfrac0.mul hhρ)
  have hrootY : Measurable fun t : Tail n =>
      (tailProc M σ Pa n ω t).rootY l (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
        ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p) := by
    change Measurable fun t : Tail n =>
      ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p : ℝ) *
          (tailProc M σ Pa n ω t).sh (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c -
        frac Pa.J (Choices.scl n ω.2 l).2 ((if h : l < n then t ⟨l, h⟩ else 0) 1) *
          (tailProc M σ Pa n ω t).sh (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c
    exact (hvR.mul hsh).sub (hfrac1.mul hsh)
  have hrootW : Measurable fun t : Tail n => rootW (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) :=
    measurable_const.mul hhρ
  have hrootH : Measurable fun t : Tail n =>
      (tailProc M σ Pa n ω t).rootH (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c :=
    measurable_const.mul hsh
  have hcellAt : ∀ (j : ℕ) (q : Fin M.N), Measurable fun t : Tail n =>
      (tailProc M σ Pa n ω t).cellAt l (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
        ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p) j q := by
    intro j q
    change Measurable fun t : Tail n =>
      (⌊(2 : ℝ) ^ j * ((treeInput M σ).x q -
          (tailProc M σ Pa n ω t).rootX l (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) /
          rootW (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)⌋,
       ⌊(2 : ℝ) ^ j * (((treeInput M σ).y q - (treeInput M σ).sc c * (treeInput M σ).x q) -
          (tailProc M σ Pa n ω t).rootY l (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
            ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p)) /
          (tailProc M σ Pa n ω t).rootH (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c⌋)
    exact (Int.measurable_floor.comp
      ((measurable_const.mul (measurable_const.sub hrootX)).div hrootW)).prodMk
      (Int.measurable_floor.comp
        ((measurable_const.mul (measurable_const.sub hrootY)).div hrootH))
  have hcellTab : HasCountableFibers fun t : Tail n => fun (j : Fin B) (q : Fin M.N) =>
      (tailProc M σ Pa n ω t).cellAt l (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
        ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p) j.1 q :=
    hasCountableFibers_pi fun j => hasCountableFibers_pi fun q =>
      (hasCountableFibers_of_measurable (measurable_fst.comp (hcellAt j.1 q))).prodMk
        (hasCountableFibers_of_measurable (measurable_snd.comp (hcellAt j.1 q)))
  have hfarXTab : HasCountableFibers fun t : Tail n => fun (j : Fin B) (q : Fin M.N) =>
      (tailProc M σ Pa n ω t).farX l (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
        ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p) j.1 q := by
    refine hasCountableFibers_pi fun j => hasCountableFibers_pi fun q => ?_
    unfold Proc.farX
    refine hasCountableFibers_of_measurable (measurable_decide ?_)
    have hc1 : Measurable fun t : Tail n =>
        (((tailProc M σ Pa n ω t).cellAt l (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
          ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p) j.1 q).1 : ℝ) :=
      (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_fst.comp (hcellAt j.1 q))
    exact measurableSet_lt
      (measurable_const.mul (hrootW.div_const _))
      ((measurable_const.sub
        (hrootX.add ((hc1.add measurable_const).mul (hrootW.div_const _)))).abs)
  have hfarYTab : HasCountableFibers fun t : Tail n => fun (j : Fin B) (q : Fin M.N) =>
      (tailProc M σ Pa n ω t).farY l (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
        ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p) j.1 q := by
    refine hasCountableFibers_pi fun j => hasCountableFibers_pi fun q => ?_
    unfold Proc.farY
    refine hasCountableFibers_of_measurable (measurable_decide ?_)
    have hsy : Measurable fun t : Tail n => (tailProc M σ Pa n ω t).sy c q := by
      have e : (fun t : Tail n => (tailProc M σ Pa n ω t).sy c q) =
          fun _ => (treeInput M σ).y q - (treeInput M σ).sc c * (treeInput M σ).x q := rfl
      rw [e]
      exact measurable_const
    have hc2 : Measurable fun t : Tail n =>
        (((tailProc M σ Pa n ω t).cellAt l (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) c
          ((tailProc M σ Pa n ω t).vIdx (hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)) c p) j.1 q).2 : ℝ) :=
      (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_snd.comp (hcellAt j.1 q))
    exact measurableSet_lt
      (measurable_const.mul (hrootH.div_const _))
      ((hsy.sub
        (hrootY.add ((hc2.add measurable_const).mul (hrootH.div_const _)))).abs)
  exact (hasCountableFibers_of_measurable hv).prodMk (hstrip.prodMk (hloc.prodMk (hgood.prodMk
    (hatom.prodMk (hcellTab.prodMk (hfarXTab.prodMk hfarYTab))))))

private theorem stepFeatOf_congr (M : TreeModel) (σ : SegPar)
    (π₁ π₂ : Proc M.N M.Φ (ℕ × ℤ))
    (hI₁ : π₁.toInput = treeInput M σ) (hI₂ : π₂.toInput = treeInput M σ)
    (hb0 : 1 ≤ π₁.b0) (hCc : π₁.Cc = π₂.Cc)
    {ND B : ℕ} (hB : ND + 1 < B)
    (hND : ∀ p q : Fin M.N, p ≠ q → (2 : ℝ) ≤ 2 ^ ND * |M.F.x p - M.F.x q|)
    (l : ℕ) (p : Fin M.N) (c₀ c : ℕ × ℤ)
    (hsc : π₁.scale l (c₀, π₁.RecF l p c₀) = π₂.scale l (c₀, π₂.RecF l p c₀))
    (hf : stepFeatOf π₁ B l p c₀ c = stepFeatOf π₂ B l p c₀ c) :
    π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p = π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p ∧
    π₁.strip (hρ (c₀, π₁.RecF l p c₀)) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) =
      π₂.strip (hρ (c₀, π₂.RecF l p c₀)) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) ∧
    (π₁.Good (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p ↔
      π₂.Good (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p) ∧
    (∀ (hg₁ : π₁.Good (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p)
       (hg₂ : π₂.Good (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p),
      π₁.lvl (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ =
        π₂.lvl (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ ∧
      π₁.lvl (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ ≤ ND ∧
      π₁.lmass (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ =
        π₂.lmass (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ ∧
      (π₁.Reg (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ ↔
        π₂.Reg (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂) ∧
      π₁.centre (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ =
        π₂.centre (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ ∧
      (∀ j ≤ ND,
        (π₁.tree (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁).mass j ⟨p, hg₁.1⟩ =
          (π₂.tree (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂).mass j ⟨p, hg₂.1⟩) ∧
      (∀ j ≤ ND,
        (∑ q ∈ univ.filter (fun q =>
            (π₁.tree (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁).cell j q =
              (π₁.tree (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁).cell j ⟨p, hg₁.1⟩ ∧
            ((π₁.tree (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁).cell (j + 1) q).1 =
              ((π₁.tree (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁).cell (j + 1) ⟨p, hg₁.1⟩).1),
            (π₁.tree (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁).σ q) =
        (∑ q ∈ univ.filter (fun q =>
            (π₂.tree (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂).cell j q =
              (π₂.tree (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂).cell j ⟨p, hg₂.1⟩ ∧
            ((π₂.tree (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂).cell (j + 1) q).1 =
              ((π₂.tree (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂).cell (j + 1) ⟨p, hg₂.1⟩).1),
            (π₂.tree (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂).σ q))) ∧
    (∀ j < B, ∀ q,
      π₁.cellAt l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) j q =
        π₂.cellAt l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) j q ∧
      π₁.farX l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) j q =
        π₂.farX l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) j q ∧
      π₁.farY l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) j q =
        π₂.farY l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) j q) := by
  have hv := congrArg (fun x => x.1) hf
  have hstrip : π₁.strip (hρ (c₀, π₁.RecF l p c₀)) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) =
      π₂.strip (hρ (c₀, π₂.RecF l p c₀)) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) := by
    ext q
    exact decide_eq_decide.1 (congrFun (congrArg (fun x => x.2.1) hf) q)
  have hloc : π₁.locSet (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) =
      π₂.locSet (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) := by
    ext q
    exact decide_eq_decide.1 (congrFun (congrArg (fun x => x.2.2.1) hf) q)
  have hgood : π₁.Good (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p ↔
      π₂.Good (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p :=
    decide_eq_decide.1 (congrArg (fun x => x.2.2.2.1) hf)
  have hatom : π₁.atomW (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) =
      π₂.atomW (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) := by
    ext g
    exact decide_eq_decide.1 (congrFun (congrArg (fun x => x.2.2.2.2.1) hf) g)
  have htab : ∀ j < B, ∀ q,
      π₁.cellAt l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) j q =
        π₂.cellAt l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) j q ∧
      π₁.farX l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) j q =
        π₂.farX l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) j q ∧
      π₁.farY l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) j q =
        π₂.farY l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) j q := fun j hj q =>
    ⟨congrFun (congrFun (congrArg (fun x => x.2.2.2.2.2.1) hf) ⟨j, hj⟩) q,
     congrFun (congrFun (congrArg (fun x => x.2.2.2.2.2.2.1) hf) ⟨j, hj⟩) q,
     congrFun (congrFun (congrArg (fun x => x.2.2.2.2.2.2.2) hf) ⟨j, hj⟩) q⟩
  refine ⟨hv, hstrip, hgood, ?_, htab⟩
  intro hg₁ hg₂
  have hP : π₁.P = π₂.P := (congrArg Input.P hI₁).trans (congrArg Input.P hI₂).symm
  have hμ : π₁.μ = π₂.μ := (congrArg Input.μ hI₁).trans (congrArg Input.μ hI₂).symm
  have hσraw : ∀ q, π₁.σraw (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) q =
      π₂.σraw (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) q := by
    intro q
    unfold Proc.σraw
    rw [hatom, hP, hμ]
  have hσZ : π₁.σZ (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) =
      π₂.σZ (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) := by
    unfold Proc.σZ
    rw [hloc]
    exact sum_congr rfl fun q _ => hσraw q
  have hσloc : ∀ q (hq₁ : q ∈ π₁.locSet (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p))
      (hq₂ : q ∈ π₂.locSet (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p)),
      (π₁.tree (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁).σ ⟨q, hq₁⟩ =
      (π₂.tree (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂).σ ⟨q, hq₂⟩ := by
    intro q hq₁ hq₂
    change π₁.σloc (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) ⟨q, hq₁⟩ =
      π₂.σloc (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) ⟨q, hq₂⟩
    unfold Proc.σloc
    rw [hσZ, hσraw q, hloc]
  have hcell_eq : ∀ j ≤ ND + 1, ∀ q
      (hq₁ : q ∈ π₁.locSet (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p))
      (hq₂ : q ∈ π₂.locSet (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p)),
      (π₁.tree (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁).cell j ⟨q, hq₁⟩ =
      (π₂.tree (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂).cell j ⟨q, hq₂⟩ := by
    intro j hj q _ _
    exact (htab j (by omega) q).1
  have hsing : ∀ x,
      ((π₁.tree (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁).node ND x).card ≤ 1 :=
    node_card_le_one_of_sep M σ π₁ hI₁ hb0 hND l p c₀ c _ hg₁
  obtain ⟨hlvl, hlvlND, hmass, hcen, huNum⟩ := tree_eq_of_eq hloc
    (π₁.tree (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁)
    (π₂.tree (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂)
    ND (π₁.scale l (c₀, π₁.RecF l p c₀)) p hg₁.1 hg₂.1 hσloc hcell_eq hsing
  have hlvl' : π₁.lvl (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ =
      π₂.lvl (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ := by
    unfold Proc.lvl
    rw [← hsc]
    exact hlvl
  have hlvlND' : π₁.lvl (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ ≤ ND :=
    hlvlND
  have hlmass : π₁.lmass (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ =
      π₂.lmass (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ := by
    unfold Proc.lmass
    rw [← hlvl']
    exact hmass _ hlvlND'
  have hReg : π₁.Reg (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ ↔
      π₂.Reg (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ := by
    unfold Proc.Reg
    rw [hlmass, hsc, hCc]
  have hcentre : π₁.centre (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ =
      π₂.centre (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ := by
    unfold Proc.centre
    rw [← hsc, ← hlvl']
    exact hcen _ (Nat.sub_le _ 1 |>.trans hlvlND')
  exact ⟨hlvl', hlvlND', hlmass, hReg, hcentre, hmass, huNum⟩

private theorem encDisc_stepRec_of_stepFeatOf (M : TreeModel) (σ : SegPar)
    (π₁ π₂ : Proc M.N M.Φ (ℕ × ℤ))
    (hI₁ : π₁.toInput = treeInput M σ) (hI₂ : π₂.toInput = treeInput M σ)
    (hb0 : 1 ≤ π₁.b0) (hb0_eq : π₁.b0 = π₂.b0) (hCc : π₁.Cc = π₂.Cc)
    {ND B : ℕ} (hB : ND + π₁.b0 + 1 < B)
    (hND : ∀ p q : Fin M.N, p ≠ q → (2 : ℝ) ≤ 2 ^ ND * |M.F.x p - M.F.x q|)
    (l : ℕ) (p : Fin M.N) (c₀ c : ℕ × ℤ)
    (hsc : π₁.scale l (c₀, π₁.RecF l p c₀) = π₂.scale l (c₀, π₂.RecF l p c₀))
    (hf : stepFeatOf π₁ B l p c₀ c = stepFeatOf π₂ B l p c₀ c) :
    encDisc (π₁.stepRec l (π₁.RecF l) (c₀, π₁.RecF l p c₀) p c) =
      encDisc (π₂.stepRec l (π₂.RecF l) (c₀, π₂.RecF l p c₀) p c) := by
  obtain ⟨hv, hstrip, hgood, htree, htab⟩ := stepFeatOf_congr M σ π₁ π₂ hI₁ hI₂ hb0 hCc
    (by omega) hND l p c₀ c hsc hf
  have hsel_eq : π₁.sel (l + 1) p c = π₂.sel (l + 1) p c :=
    congrFun (congrFun (congrFun ((congrArg Input.sel hI₁).trans (congrArg Input.sel hI₂).symm) (l + 1)) p) c
  unfold Proc.stepRec
  by_cases hsel : π₁.sel (l + 1) p c = true
  · have hsel2 : π₂.sel (l + 1) p c = true := hsel_eq ▸ hsel
    rw [ite_eq_left hsel, ite_eq_left hsel2]
    by_cases hg₁ : π₁.Good (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p
    · have hg₂ := hgood.1 hg₁
      rw [dite_eq_left hg₁, dite_eq_left hg₂]
      obtain ⟨hlvl, hlvlND, hlmass, hReg, hcentre, _, _⟩ := htree hg₁ hg₂
      unfold Proc.selRec
      by_cases hr₁ : π₁.Reg (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c
          (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁
      · have hr₂ := hReg.1 hr₁
        rw [ite_eq_left hr₁, ite_eq_left hr₂]
        have hkb : π₁.lvl (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c
            (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ + π₁.b0 < B := by omega
        have hcell_p : π₁.cellAt l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p)
            (π₁.lvl (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ + π₁.b0) p =
          π₂.cellAt l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p)
            (π₂.lvl (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ + π₂.b0) p := by
          rw [← hlvl, ← hb0_eq]
          exact (htab _ hkb p).1
        have hVset : π₁.Vset l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p)
            (π₁.lvl (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ + π₁.b0)
            (π₁.cellAt l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p)
              (π₁.lvl (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ + π₁.b0) p) =
          π₂.Vset l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p)
            (π₂.lvl (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ + π₂.b0)
            (π₂.cellAt l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p)
              (π₂.lvl (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ + π₂.b0) p) := by
          ext q
          simp only [Proc.Vset, mem_filter, mem_univ, true_and]
          rw [hcell_p, ← hlvl, ← hb0_eq, (htab _ hkb q).1]
        exact encDisc_eq hv rfl (congrArg₂ Lab.leaf hlvl hcell_p) (congrArg₂ (· ∩ ·) hstrip hVset)
      · have hr₂ : ¬ π₂.Reg (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c
            (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ := fun h => hr₁ (hReg.2 h)
        rw [ite_eq_right hr₁, ite_eq_right hr₂]
        have hkm : π₁.lvl (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c
            (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ - 1 < B := by omega
        have hfx : π₁.farX l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p)
            (π₁.lvl (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ - 1) p =
          π₂.farX l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p)
            (π₂.lvl (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ - 1) p := by
          rw [← hlvl]
          exact (htab _ hkm p).2.1
        have hfy : π₁.farY l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p)
            (π₁.lvl (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ - 1) p =
          π₂.farY l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p)
            (π₂.lvl (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ - 1) p := by
          rw [← hlvl]
          exact (htab _ hkm p).2.2
        exact encDisc_eq hv rfl (by dsimp only; rw [hlmass, hsc, hcentre, hfx, hfy]) hstrip
    · have hg₂ : ¬ π₂.Good (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p :=
        fun h => hg₁ (hgood.2 h)
      rw [dite_eq_right hg₁, dite_eq_right hg₂]
      exact encDisc_eq hv rfl rfl hstrip
  · have hsel2 : π₂.sel (l + 1) p c ≠ true := hsel_eq ▸ hsel
    rw [ite_eq_right hsel, ite_eq_right hsel2]
    exact encDisc_eq hv rfl rfl hstrip

private theorem stepModeOf_of_stepFeatOf (M : TreeModel) (σ : SegPar)
    (π₁ π₂ : Proc M.N M.Φ (ℕ × ℤ))
    (hI₁ : π₁.toInput = treeInput M σ) (hI₂ : π₂.toInput = treeInput M σ)
    (hb0 : 1 ≤ π₁.b0) (hb0_eq : π₁.b0 = π₂.b0) (hCc : π₁.Cc = π₂.Cc)
    {ND B : ℕ} (hB : ND + π₁.b0 + 1 < B)
    (hND : ∀ p q : Fin M.N, p ≠ q → (2 : ℝ) ≤ 2 ^ ND * |M.F.x p - M.F.x q|)
    (l : ℕ) (p : Fin M.N) (c₀ c : ℕ × ℤ)
    (hsc : π₁.scale l (c₀, π₁.RecF l p c₀) = π₂.scale l (c₀, π₂.RecF l p c₀))
    (hf : stepFeatOf π₁ B l p c₀ c = stepFeatOf π₂ B l p c₀ c) :
    stepModeOf π₁ l p c₀ c = stepModeOf π₂ l p c₀ c := by
  obtain ⟨_, _, hgood, htree, htab⟩ := stepFeatOf_congr M σ π₁ π₂ hI₁ hI₂ hb0 hCc
    (by omega) hND l p c₀ c hsc hf
  have hsel_eq : π₁.sel (l + 1) p c = π₂.sel (l + 1) p c :=
    congrFun (congrFun (congrFun ((congrArg Input.sel hI₁).trans (congrArg Input.sel hI₂).symm) (l + 1)) p) c
  unfold stepModeOf
  by_cases hsel : π₁.sel (l + 1) p c = true
  · have hsel2 : π₂.sel (l + 1) p c = true := hsel_eq ▸ hsel
    rw [ite_eq_left hsel, ite_eq_left hsel2]
    by_cases hg₁ : π₁.Good (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p
    · have hg₂ := hgood.1 hg₁
      rw [dite_eq_left hg₁, dite_eq_left hg₂]
      obtain ⟨hlvl, hlvlND, _, hReg, _, _, _⟩ := htree hg₁ hg₂
      by_cases hr₁ : π₁.Reg (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c
          (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁
      · have hr₂ := hReg.1 hr₁
        rw [ite_eq_left hr₁, ite_eq_left hr₂]
        have hkb : π₁.lvl (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c
            (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ + π₁.b0 < B := by omega
        have hcell_p : π₁.cellAt l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p)
            (π₁.lvl (π₁.RecF l) l (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p hg₁ + π₁.b0) p =
          π₂.cellAt l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p)
            (π₂.lvl (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ + π₂.b0) p := by
          rw [← hlvl, ← hb0_eq]
          exact (htab _ hkb p).1
        exact Prod.ext rfl (Prod.ext (congrArg₂ (· + ·) hlvl hb0_eq) (congrArg Prod.fst hcell_p))
      · have hr₂ : ¬ π₂.Reg (π₂.RecF l) l (c₀, π₂.RecF l p c₀) c
            (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p hg₂ := fun h => hr₁ (hReg.2 h)
        rw [ite_eq_right hr₁, ite_eq_right hr₂]
    · have hg₂ : ¬ π₂.Good (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p :=
        fun h => hg₁ (hgood.2 h)
      rw [dite_eq_right hg₁, dite_eq_right hg₂]
  · have hsel2 : π₂.sel (l + 1) p c ≠ true := hsel_eq ▸ hsel
    rw [ite_eq_right hsel, ite_eq_right hsel2]

private theorem get_RecF_succ_lt {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]
    (π : Proc N Φ C) (l : ℕ) (p : Fin N) (c c₀ : C) (hc₀ : π.parent l c = c₀)
    (k : Fin (l + 1)) (hk : k.1 < l) :
    (π.RecF (l + 1) p c).get ⟨k.1, by rw [π.length_RecF]; exact k.2⟩ =
      (π.RecF l p c₀).get ⟨k.1, by rw [π.length_RecF]; exact hk⟩ := by
  subst hc₀
  simp only [List.get_eq_getElem, Proc.RecF_succ]
  exact List.getElem_append_left (by rw [π.length_RecF]; exact hk)

private theorem get_RecF_succ_last {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]
    (π : Proc N Φ C) (l : ℕ) (p : Fin N) (c c₀ : C) (hc₀ : π.parent l c = c₀)
    (k : Fin (l + 1)) (hkl : k.1 = l) :
    (π.RecF (l + 1) p c).get ⟨k.1, by rw [π.length_RecF]; exact k.2⟩ =
      π.stepRec l (π.RecF l) (c₀, π.RecF l p c₀) p c := by
  subst hc₀
  simp only [List.get_eq_getElem, Proc.RecF_succ]
  have hlen : (π.RecF l p (π.parent l c)).length = l := π.length_RecF l p _
  rw [List.getElem_append_right (by omega)]
  simp [hlen, hkl]

private theorem measurable_step_disc (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (hb0 : 1 ≤ Pa.b0) (ω : Choices.Draw n Pa.nR Pa.J)
    {ND : ℕ} (hND : ∀ p q : Fin M.N, p ≠ q → (2 : ℝ) ≤ 2 ^ ND * |M.F.x p - M.F.x q|)
    (l : ℕ) (p : Fin M.N) (c₀ c : ℕ × ℤ)
    (hfeat : HasCountableFibers fun t : Tail n => stepFeatOf (tailProc M σ Pa n ω t) (ND + Pa.b0 + 2) l p c₀ c) :
    Measurable fun t : Tail n =>
      encDisc ((tailProc M σ Pa n ω t).stepRec l ((tailProc M σ Pa n ω t).RecF l)
        (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) p c) :=
  hfeat.measurable_of_factors fun t₁ t₂ hf =>
    encDisc_stepRec_of_stepFeatOf M σ (tailProc M σ Pa n ω t₁) (tailProc M σ Pa n ω t₂)
      (tailProc_toInput M σ Pa n ω t₁) (tailProc_toInput M σ Pa n ω t₂)
      hb0 ((tailProc_b0 M σ Pa n ω t₁).trans (tailProc_b0 M σ Pa n ω t₂).symm)
      ((tailProc_Cc M σ Pa n ω t₁).trans (tailProc_Cc M σ Pa n ω t₂).symm)
      (by rw [tailProc_b0]; omega) hND l p c₀ c
      ((tailProc_scale M σ Pa n ω t₁ l _).trans (tailProc_scale M σ Pa n ω t₂ l _).symm) hf

private theorem measurable_step_mode (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (hb0 : 1 ≤ Pa.b0) (ω : Choices.Draw n Pa.nR Pa.J)
    {ND : ℕ} (hND : ∀ p q : Fin M.N, p ≠ q → (2 : ℝ) ≤ 2 ^ ND * |M.F.x p - M.F.x q|)
    (l : ℕ) (p : Fin M.N) (c₀ c : ℕ × ℤ)
    (hfeat : HasCountableFibers fun t : Tail n => stepFeatOf (tailProc M σ Pa n ω t) (ND + Pa.b0 + 2) l p c₀ c) :
    Measurable fun t : Tail n => stepModeOf (tailProc M σ Pa n ω t) l p c₀ c :=
  hfeat.measurable_of_factors fun t₁ t₂ hf =>
    stepModeOf_of_stepFeatOf M σ (tailProc M σ Pa n ω t₁) (tailProc M σ Pa n ω t₂)
      (tailProc_toInput M σ Pa n ω t₁) (tailProc_toInput M σ Pa n ω t₂)
      hb0 ((tailProc_b0 M σ Pa n ω t₁).trans (tailProc_b0 M σ Pa n ω t₂).symm)
      ((tailProc_Cc M σ Pa n ω t₁).trans (tailProc_Cc M σ Pa n ω t₂).symm)
      (by rw [tailProc_b0]; omega) hND l p c₀ c
      ((tailProc_scale M σ Pa n ω t₁ l _).trans (tailProc_scale M σ Pa n ω t₂ l _).symm) hf

private theorem measurable_step_X (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (ω : Choices.Draw n Pa.nR Pa.J) (l : ℕ) (p : Fin M.N) (c₀ c : ℕ × ℤ)
    (hmode : Measurable fun t : Tail n => stepModeOf (tailProc M σ Pa n ω t) l p c₀ c)
    (hhcell : Measurable fun t : Tail n => hcell ((tailProc M σ Pa n ω t).RecF l p c₀)) :
    Measurable fun t : Tail n =>
      ((tailProc M σ Pa n ω t).stepRec l ((tailProc M σ Pa n ω t).RecF l)
        (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) p c).X := by
  have hhx0 : Measurable fun t : Tail n => hx0 (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) :=
    measurable_fst.comp hhcell
  have hhρ : Measurable fun t : Tail n => hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) :=
    measurable_snd.comp hhcell
  have hfrac0 : Measurable fun t : Tail n =>
      frac Pa.J (Choices.scl n ω.2 l).1 ((if h : l < n then t ⟨l, h⟩ else 0) 0) := by
    unfold frac
    exact (measurable_const.add (measurable_fract.comp (measurable_tail_coord n l 0))).div_const _
  have hrootX : Measurable fun t : Tail n =>
      (tailProc M σ Pa n ω t).rootX l (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) := by
    change Measurable fun t : Tail n =>
      hx0 (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) -
        frac Pa.J (Choices.scl n ω.2 l).1 ((if h : l < n then t ⟨l, h⟩ else 0) 0) *
          hρ (c₀, (tailProc M σ Pa n ω t).RecF l p c₀)
    exact hhx0.sub (hfrac0.mul hhρ)
  have hrootW : Measurable fun t : Tail n => rootW (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) :=
    measurable_const.mul hhρ
  let F : Bool × ℕ × ℤ → Tail n → ℝ × ℝ := fun m t =>
    if m.1 then
      ((tailProc M σ Pa n ω t).rootX l (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) +
          (m.2.2 : ℝ) * (rootW (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) / 2 ^ m.2.1),
       rootW (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) / 2 ^ m.2.1)
    else hcell ((tailProc M σ Pa n ω t).RecF l p c₀)
  have hF : ∀ m, Measurable (F m) := by
    intro m
    dsimp only [F]
    by_cases hm : m.1 = true
    · simp only [ite_eq_left hm]
      exact (hrootX.add (measurable_const.mul (hrootW.div_const _))).prodMk (hrootW.div_const _)
    · simp only [ite_eq_right hm]
      exact hhcell
  have hrX_eq : (fun t : Tail n =>
        ((tailProc M σ Pa n ω t).stepRec l ((tailProc M σ Pa n ω t).RecF l)
          (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) p c).X) =
      fun t => F (stepModeOf (tailProc M σ Pa n ω t) l p c₀ c) t :=
    funext fun t => stepRec_X_eq_stepModeOf (tailProc M σ Pa n ω t) l p c₀ c
  rw [hrX_eq]
  exact measurable_piecewise_countable hmode hF

private theorem measurable_recF_levels (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (hb0 : 1 ≤ Pa.b0) (ω : Choices.Draw n Pa.nR Pa.J)
    {ND : ℕ} (hND : ∀ p q : Fin M.N, p ≠ q → (2 : ℝ) ≤ 2 ^ ND * |M.F.x p - M.F.x q|) :
    ∀ (l : ℕ) (p : Fin M.N) (c : ℕ × ℤ),
      (∀ k : Fin l, Measurable (discAt M σ Pa n ω l p c k)) ∧
      (∀ k : Fin l, Measurable (xAt M σ Pa n ω l p c k)) := by
  intro l
  induction l with
  | zero =>
    intro p c
    exact ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
  | succ l ih =>
    intro p c
    let c₀ := (treeInput M σ).parent l c
    have hfeat : HasCountableFibers fun t : Tail n => stepFeatOf (tailProc M σ Pa n ω t) (ND + Pa.b0 + 2) l p c₀ c :=
      hasCountableFibers_stepFeatOf M σ Pa n ω (ND + Pa.b0 + 2) l p c₀ c ih
    have hdisc_r := measurable_step_disc M σ Pa n hb0 ω hND l p c₀ c hfeat
    have hmode := measurable_step_mode M σ Pa n hb0 ω hND l p c₀ c hfeat
    have hhcell := measurable_hcell_of_ih M σ Pa n ω l p c₀ (ih p c₀).2
    have hx_r := measurable_step_X M σ Pa n ω l p c₀ c hmode hhcell
    constructor
    · intro k
      by_cases hk : k.1 < l
      · have heq : discAt M σ Pa n ω (l + 1) p c k = discAt M σ Pa n ω l p c₀ ⟨k.1, hk⟩ :=
          funext fun t => congrArg encDisc (get_RecF_succ_lt (tailProc M σ Pa n ω t) l p c c₀ rfl k hk)
        rw [heq]
        exact (ih p c₀).1 ⟨k.1, hk⟩
      · have hkl : k.1 = l := by omega
        have heq : discAt M σ Pa n ω (l + 1) p c k = fun t =>
            encDisc ((tailProc M σ Pa n ω t).stepRec l ((tailProc M σ Pa n ω t).RecF l)
              (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) p c) :=
          funext fun t => congrArg encDisc (get_RecF_succ_last (tailProc M σ Pa n ω t) l p c c₀ rfl k hkl)
        rw [heq]
        exact hdisc_r
    · intro k
      by_cases hk : k.1 < l
      · have heq : xAt M σ Pa n ω (l + 1) p c k = xAt M σ Pa n ω l p c₀ ⟨k.1, hk⟩ :=
          funext fun t => congrArg SegRec.X (get_RecF_succ_lt (tailProc M σ Pa n ω t) l p c c₀ rfl k hk)
        rw [heq]
        exact (ih p c₀).2 ⟨k.1, hk⟩
      · have hkl : k.1 = l := by omega
        have heq : xAt M σ Pa n ω (l + 1) p c k = fun t =>
            ((tailProc M σ Pa n ω t).stepRec l ((tailProc M σ Pa n ω t).RecF l)
              (c₀, (tailProc M σ Pa n ω t).RecF l p c₀) p c).X :=
          funext fun t => congrArg SegRec.X (get_RecF_succ_last (tailProc M σ Pa n ω t) l p c c₀ rfl k hkl)
        rw [heq]
        exact hx_r

theorem measurable_Hsum (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (hA : 1 ≤ Pa.A) (hb0 : 1 ≤ Pa.b0) (ω : Choices.Draw n Pa.nR Pa.J) :
    Measurable fun t : Tail n =>
      Packing.Hsum (hyp_A (fam M σ { Pa with tail := fun l => if h : l < n then t ⟨l, h⟩ else 0 } n ω) rfl hA) n := by
  obtain ⟨ND, hND⟩ := sep_x M
  have hlevels := measurable_recF_levels M σ Pa n hb0 ω hND
  unfold Packing.Hsum Packing.Ex
  refine Finset.measurable_sum univ fun g _ => ?_
  refine measurable_const.mul ?_
  refine Finset.measurable_sum (range n) fun l _ => ?_
  set p := (treeInput M σ).P g
  set c₀ := (treeInput M σ).cell l ((treeInput M σ).S g)
  set c := (treeInput M σ).cell (l + 1) ((treeInput M σ).S g)
  have hfeat : HasCountableFibers fun t : Tail n => stepFeatOf (tailProc M σ Pa n ω t) (ND + 2) l p c₀ c :=
    hasCountableFibers_stepFeatOf M σ Pa n ω (ND + 2) l p c₀ c (hlevels l)
  refine hfeat.measurable_of_factors fun t₁ t₂ hf => ?_
  let π₁ := tailProc M σ Pa n ω t₁
  let π₂ := tailProc M σ Pa n ω t₂
  let hH₁ : π₁.Hyp := hyp_A π₁ rfl hA
  let hH₂ : π₂.Hyp := hyp_A π₂ rfl hA
  obtain ⟨_, _, _, htree, _⟩ := stepFeatOf_congr M σ π₁ π₂
    (tailProc_toInput M σ Pa n ω t₁) (tailProc_toInput M σ Pa n ω t₂)
    hb0 ((tailProc_Cc M σ Pa n ω t₁).trans (tailProc_Cc M σ Pa n ω t₂).symm)
    (by omega) hND l p c₀ c
    ((tailProc_scale M σ Pa n ω t₁ l _).trans (tailProc_scale M σ Pa n ω t₂ l _).symm) hf
  have hg₁ : π₁.Good (c₀, π₁.RecF l p c₀) c (π₁.vIdx (hρ (c₀, π₁.RecF l p c₀)) c p) p :=
    Proc.good_of_flag hH₁ l g
  have hg₂ : π₂.Good (c₀, π₂.RecF l p c₀) c (π₂.vIdx (hρ (c₀, π₂.RecF l p c₀)) c p) p :=
    Proc.good_of_flag hH₂ l g
  obtain ⟨hlvl, hlvlND, hlmass, _, _, hmass, huNum⟩ := htree hg₁ hg₂
  have hdep_eq : Proc.leafDepth hH₁ l g = Proc.leafDepth hH₂ l g := hlvl
  have hdep_le : Proc.leafDepth hH₁ l g ≤ ND := hlvlND
  have hlmass_eq : Proc.leafMass hH₁ l g = Proc.leafMass hH₂ l g := hlmass
  have hreg_eq : Proc.Regular hH₁ l g ↔ Proc.Regular hH₂ l g := by
    unfold Proc.Regular
    have hsel : π₁.selected l g ↔ π₂.selected l g := Iff.rfl
    have hDsc : π₁.Dsc l g = π₂.Dsc l g :=
      (tailProc_scale M σ Pa n ω t₁ l _).trans (tailProc_scale M σ Pa n ω t₂ l _).symm
    have hCc : π₁.Cc = π₂.Cc := (tailProc_Cc M σ Pa n ω t₁).trans (tailProc_Cc M σ Pa n ω t₂).symm
    rw [hsel, hlmass_eq, hDsc, hCc]
  change (if Proc.Regular hH₁ l g then ∑ j ∈ range (Proc.leafDepth hH₁ l g), Proc.uInfo hH₁ l g j else 0) =
    (if Proc.Regular hH₂ l g then ∑ j ∈ range (Proc.leafDepth hH₂ l g), Proc.uInfo hH₂ l g j else 0)
  by_cases hr : Proc.Regular hH₁ l g
  · rw [ite_eq_left hr, ite_eq_left (hreg_eq.1 hr), hdep_eq]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hjND : j ≤ ND := by omega
    unfold Proc.uInfo
    exact congrArg (fun x => -Real.logb 2 x) (congrArg₂ (· / ·) (huNum j hjND) (hmass j hjND))
  · rw [ite_eq_right hr, ite_eq_right (fun h => hr (hreg_eq.2 h))]

private theorem proc_congr_upto {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]
    (π₁ π₂ : Proc N Φ C) (hH₁ : π₁.Hyp) (hH₂ : π₂.Hyp) (m : ℕ)
    (hI : π₁.toInput = π₂.toInput)
    (hA : π₁.A = π₂.A) (hCc : π₁.Cc = π₂.Cc) (hb0 : π₁.b0 = π₂.b0)
    (hδK : π₁.δK = π₂.δK) (hκ : π₁.κ = π₂.κ)
    (hX : ∀ l < m, ∀ h, π₁.rootX l h = π₂.rootX l h)
    (hY : ∀ l < m, ∀ h c v, π₁.rootY l h c v = π₂.rootY l h c v)
    (hS : ∀ l < m, ∀ h, π₁.scale l h = π₂.scale l h) :
    (∀ k ≤ m, π₁.RecF k = π₂.RecF k) ∧
    Packing.Hsum hH₁ m = Packing.Hsum hH₂ m := by
  rcases π₁ with ⟨I₁, ⟨A₁, Cc₁, b0₁, δK₁, nR₁, J₁, κ₁, tail₁⟩, θ₁⟩
  rcases π₂ with ⟨I₂, ⟨A₂, Cc₂, b0₂, δK₂, nR₂, J₂, κ₂, tail₂⟩, θ₂⟩
  dsimp only at hI hA hCc hb0 hδK hκ
  subst hI hA hCc hb0 hδK hκ
  set π₁ : Proc N Φ C := ⟨I₁, ⟨A₁, Cc₁, b0₁, δK₁, nR₁, J₁, κ₁, tail₁⟩, θ₁⟩
  set π₂ : Proc N Φ C := ⟨I₁, ⟨A₁, Cc₁, b0₁, δK₁, nR₂, J₂, κ₁, tail₂⟩, θ₂⟩
  have hcellAt : ∀ l < m, ∀ h c v j q, π₁.cellAt l h c v j q = π₂.cellAt l h c v j q := by
    intro l hl h c v j q
    unfold Proc.cellAt
    rw [hX l hl h, hY l hl h c v]
    rfl
  have hVset : ∀ l < m, ∀ h c v k V, π₁.Vset l h c v k V = π₂.Vset l h c v k V := by
    intro l hl h c v k V
    ext q
    simp only [Proc.Vset, mem_filter, mem_univ, true_and, hcellAt l hl h c v k q]
  have hnewX : ∀ l < m, ∀ h k a, π₁.newX l h k a = π₂.newX l h k a := by
    intro l hl h k a
    unfold Proc.newX
    rw [hX l hl h]
  have hfarX : ∀ l < m, ∀ h c v j q, π₁.farX l h c v j q = π₂.farX l h c v j q := by
    intro l hl h c v j q
    unfold Proc.farX
    rw [hX l hl h, hcellAt l hl h c v j q]
  have hfarY : ∀ l < m, ∀ h c v j q, π₁.farY l h c v j q = π₂.farY l h c v j q := by
    intro l hl h c v j q
    unfold Proc.farY
    rw [hY l hl h c v, hcellAt l hl h c v j q]
    rfl
  have htree : ∀ prev l (hl : l < m) h c v p (hg : π₁.Good h c v p),
      π₁.tree prev l h c v p hg = π₂.tree prev l h c v p hg := by
    intro prev l hl h c v p hg
    refine tree_ext rfl ?_
    funext j q
    exact hcellAt l hl h c v j q.1
  have hlvl : ∀ prev l (hl : l < m) h c v p (hg : π₁.Good h c v p),
      π₁.lvl prev l h c v p hg = π₂.lvl prev l h c v p hg := by
    intro prev l hl h c v p hg
    unfold Proc.lvl
    rw [htree prev l hl h c v p hg, hS l hl h]
    rfl
  have hlmass : ∀ prev l (hl : l < m) h c v p (hg : π₁.Good h c v p),
      π₁.lmass prev l h c v p hg = π₂.lmass prev l h c v p hg := by
    intro prev l hl h c v p hg
    unfold Proc.lmass
    rw [htree prev l hl h c v p hg, hlvl prev l hl h c v p hg]
    rfl
  have hReg : ∀ prev l (hl : l < m) h c v p (hg : π₁.Good h c v p),
      π₁.Reg prev l h c v p hg ↔ π₂.Reg prev l h c v p hg := by
    intro prev l hl h c v p hg
    unfold Proc.Reg
    rw [hlmass prev l hl h c v p hg, hS l hl h]
  have hcentre : ∀ prev l (hl : l < m) h c v p (hg : π₁.Good h c v p),
      π₁.centre prev l h c v p hg = π₂.centre prev l h c v p hg := by
    intro prev l hl h c v p hg
    unfold Proc.centre
    rw [htree prev l hl h c v p hg, hS l hl h, hlvl prev l hl h c v p hg]
    rfl
  have hselRec : ∀ prev l (hl : l < m) h c v p (hg : π₁.Good h c v p),
      π₁.selRec prev l h c v p hg = π₂.selRec prev l h c v p hg := by
    intro prev l hl h c v p hg
    unfold Proc.selRec
    by_cases hr : π₁.Reg prev l h c v p hg
    · have hr' := (hReg prev l hl h c v p hg).1 hr
      rw [ite_eq_left hr, ite_eq_left hr']
      have h1 := hlvl prev l hl h c v p hg
      have h2 : π₁.cellAt l h c v (π₁.lvl prev l h c v p hg + π₁.b0) p =
          π₂.cellAt l h c v (π₂.lvl prev l h c v p hg + π₂.b0) p := by
        change π₁.cellAt l h c v (π₁.lvl prev l h c v p hg + b0₁) p =
          π₂.cellAt l h c v (π₂.lvl prev l h c v p hg + b0₁) p
        rw [← h1]
        exact hcellAt l hl h c v _ p
      have h3 : π₁.Vset l h c v (π₁.lvl prev l h c v p hg + π₁.b0)
            (π₁.cellAt l h c v (π₁.lvl prev l h c v p hg + π₁.b0) p) =
          π₂.Vset l h c v (π₂.lvl prev l h c v p hg + π₂.b0)
            (π₂.cellAt l h c v (π₂.lvl prev l h c v p hg + π₂.b0) p) := by
        rw [h2]
        change π₁.Vset l h c v (π₁.lvl prev l h c v p hg + b0₁) _ =
          π₂.Vset l h c v (π₂.lvl prev l h c v p hg + b0₁) _
        rw [← h1]
        exact hVset l hl h c v _ _
      have h4 : π₁.newX l h (π₁.lvl prev l h c v p hg + π₁.b0)
            (π₁.cellAt l h c v (π₁.lvl prev l h c v p hg + π₁.b0) p).1 =
          π₂.newX l h (π₂.lvl prev l h c v p hg + π₂.b0)
            (π₂.cellAt l h c v (π₂.lvl prev l h c v p hg + π₂.b0) p).1 := by
        rw [h2]
        change π₁.newX l h (π₁.lvl prev l h c v p hg + b0₁) _ =
          π₂.newX l h (π₂.lvl prev l h c v p hg + b0₁) _
        rw [← h1]
        exact hnewX l hl h _ _
      exact segRec_mk_congr rfl rfl (congrArg₂ Lab.leaf h1 h2)
        (congrArg (π₁.strip (hρ h) c v ∩ ·) h3) h4
    · have hr' : ¬ π₂.Reg prev l h c v p hg := fun h' => hr ((hReg prev l hl h c v p hg).2 h')
      rw [ite_eq_right hr, ite_eq_right hr']
      have h1 := hlvl prev l hl h c v p hg
      have h2 := hlmass prev l hl h c v p hg
      have h3 := hS l hl h
      have h4 := hcentre prev l hl h c v p hg
      have h5 : π₁.farX l h c v (π₁.lvl prev l h c v p hg - 1) p =
          π₂.farX l h c v (π₂.lvl prev l h c v p hg - 1) p := by
        rw [← h1]
        exact hfarX l hl h c v _ p
      have h6 : π₁.farY l h c v (π₁.lvl prev l h c v p hg - 1) p =
          π₂.farY l h c v (π₂.lvl prev l h c v p hg - 1) p := by
        rw [← h1]
        exact hfarY l hl h c v _ p
      have hlab : (if π₁.lmass prev l h c v p hg ≤ 2 ^ (-π₁.scale l h) then
            Lab.heavy (π₁.centre prev l h c v p hg)
              (π₁.farX l h c v (π₁.lvl prev l h c v p hg - 1) p)
              (π₁.farY l h c v (π₁.lvl prev l h c v p hg - 1) p)
          else Lab.single) =
          (if π₂.lmass prev l h c v p hg ≤ 2 ^ (-π₂.scale l h) then
            Lab.heavy (π₂.centre prev l h c v p hg)
              (π₂.farX l h c v (π₂.lvl prev l h c v p hg - 1) p)
              (π₂.farY l h c v (π₂.lvl prev l h c v p hg - 1) p)
          else Lab.single) := by
        rw [h2, h3, h4, h5, h6]
      exact segRec_mk_congr rfl rfl hlab rfl rfl
  have hstep : ∀ l (hl : l < m) prev h p c, π₁.stepRec l prev h p c = π₂.stepRec l prev h p c := by
    intro l hl prev h p c
    unfold Proc.stepRec
    by_cases hs : I₁.sel (l + 1) p c = true
    · change (if I₁.sel (l + 1) p c = true then _ else _) = (if I₁.sel (l + 1) p c = true then _ else _)
      rw [ite_eq_left hs, ite_eq_left hs]
      by_cases hg : π₁.Good h c (π₁.vIdx (hρ h) c p) p
      · have hg' : π₂.Good h c (π₂.vIdx (hρ h) c p) p := hg
        rw [dite_eq_left hg, dite_eq_left hg']
        exact hselRec prev l hl h c (π₁.vIdx (hρ h) c p) p hg
      · have hg' : ¬ π₂.Good h c (π₂.vIdx (hρ h) c p) p := hg
        rw [dite_eq_right hg, dite_eq_right hg']
        rfl
    · change (if I₁.sel (l + 1) p c = true then _ else _) = (if I₁.sel (l + 1) p c = true then _ else _)
      rw [ite_eq_right hs, ite_eq_right hs]
      rfl
  have hRecF : ∀ k ≤ m, π₁.RecF k = π₂.RecF k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      funext p c
      rw [Proc.RecF_succ, Proc.RecF_succ, ih (by omega), hstep k (by omega)]
  refine ⟨hRecF, ?_⟩
  unfold Packing.Hsum Packing.Ex
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  have hrec := hRecF l (by omega)
  have hhist : π₁.hist l g = π₂.hist l g := by
    unfold Proc.hist Proc.histW
    rw [hrec]
  have hv : π₁.vOf l g = π₂.vOf l g := by
    unfold Proc.vOf
    rw [hhist]
    rfl
  have hloc : π₁.locOf l g = π₂.locOf l g := by
    unfold Proc.locOf
    rw [hhist, hv]
    rfl
  have hDsc : π₁.Dsc l g = π₂.Dsc l g := by
    unfold Proc.Dsc
    rw [hS l hl, hhist]
  have hσ_eq : ∀ q (hq₁ : q ∈ π₁.locOf l g) (hq₂ : q ∈ π₂.locOf l g),
      (Proc.treeOf hH₁ l g).σ ⟨q, hq₁⟩ = (Proc.treeOf hH₂ l g).σ ⟨q, hq₂⟩ := by
    intro q hq₁ hq₂
    change π₁.σloc (π₁.RecF l) l (π₁.hist l g) (π₁.cOf l g) (π₁.vOf l g) ⟨q, hq₁⟩ =
      π₂.σloc (π₂.RecF l) l (π₂.hist l g) (π₂.cOf l g) (π₂.vOf l g) ⟨q, hq₂⟩
    unfold Proc.σloc Proc.σZ Proc.σraw Proc.atomW
    simp only [hrec, hhist, hv]
    rfl
  have hcell_eq : ∀ j q (hq₁ : q ∈ π₁.locOf l g) (hq₂ : q ∈ π₂.locOf l g),
      (Proc.treeOf hH₁ l g).cell j ⟨q, hq₁⟩ = (Proc.treeOf hH₂ l g).cell j ⟨q, hq₂⟩ := by
    intro j q _ _
    change π₁.cellAt l (π₁.hist l g) (π₁.cOf l g) (π₁.vOf l g) j q =
      π₂.cellAt l (π₂.hist l g) (π₂.cOf l g) (π₂.vOf l g) j q
    rw [hcellAt l hl, hhist, hv]
    rfl
  obtain ⟨hld, hlm, hu⟩ := tree_congr_all hloc (Proc.treeOf hH₁ l g) (Proc.treeOf hH₂ l g)
    (π₁.Dsc l g) (I₁.P g) (Proc.good_of_flag hH₁ l g).1 (Proc.good_of_flag hH₂ l g).1 hσ_eq hcell_eq
  have hdep_eq : Proc.leafDepth hH₁ l g = Proc.leafDepth hH₂ l g := by
    unfold Proc.leafDepth
    rw [← hDsc]
    exact hld
  have hmass_eq : Proc.leafMass hH₁ l g = Proc.leafMass hH₂ l g := by
    unfold Proc.leafMass Proc.leafDepth
    rw [← hDsc]
    exact hlm
  have hreg_eq : Proc.Regular hH₁ l g ↔ Proc.Regular hH₂ l g := by
    unfold Proc.Regular
    rw [hmass_eq, hDsc]
    rfl
  by_cases hr : Proc.Regular hH₁ l g
  · rw [ite_eq_left hr, ite_eq_left (hreg_eq.1 hr), hdep_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Proc.uInfo
    exact congrArg (fun x => -Real.logb 2 x) (hu j)
  · rw [ite_eq_right hr, ite_eq_right (fun h => hr (hreg_eq.2 h))]

private theorem shiftEquiv1_mem_Ico (J : ℕ) (a : Fin (2 ^ J)) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) : shiftEquiv1 J a x ∈ Set.Ico (0 : ℝ) 1 := by
  simp only [shiftEquiv1, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_Ico] at hx ⊢
  have h2 : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  constructor
  · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) hx.1) h2.le
  · rw [div_lt_one h2]
    have ha : (a.val : ℝ) + 1 ≤ (2 : ℝ) ^ J := by exact_mod_cast a.isLt
    linarith [hx.2]

theorem Hsum_shift_eq (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (hA : 1 ≤ Pa.A) (d : Fin n → Fin Pa.nR) (a : Fin n → Choices.Shift Pa.J)
    (t : Tail n) (ht : ∀ (l : Fin n) (c : Fin 2), t l c ∈ Set.Ico (0 : ℝ) 1) :
    Packing.Hsum (hyp_A (fam M σ { Pa with tail := fun l => if h : l < n then t ⟨l, h⟩ else 0 } n (d, a)) rfl hA) n =
    Packing.Hsum (hyp_A (fam M σ { Pa with J := 0, tail := fun l => if h : l < n then shiftEquiv n Pa.J a t ⟨l, h⟩ else 0 } n
      (d, fun _ => (⟨0, Nat.two_pow_pos 0⟩, ⟨0, Nat.two_pow_pos 0⟩))) rfl hA) n := by
  let z0 : Choices.Shift 0 := (⟨0, Nat.two_pow_pos 0⟩, ⟨0, Nat.two_pow_pos 0⟩)
  set π₁ := fam M σ { Pa with tail := fun l => if h : l < n then t ⟨l, h⟩ else 0 } n (d, a)
  set π₂ := fam M σ { Pa with J := 0, tail := fun l => if h : l < n then shiftEquiv n Pa.J a t ⟨l, h⟩ else 0 } n
    (d, fun _ => z0)
  refine (proc_congr_upto π₁ π₂ (hyp_A π₁ rfl hA) (hyp_A π₂ rfl hA) n
    rfl rfl rfl rfl rfl rfl ?_ ?_ ?_).2
  · intro l hl h
    unfold Proc.rootX
    congr 1
    congr 1
    have h1 : (π₁.θ l h).1 = (a ⟨l, hl⟩).1 := congrArg Prod.fst (Choices.scl_of_lt a hl)
    have h2 : (π₂.θ l h).1 = z0.1 := congrArg Prod.fst (Choices.scl_of_lt (fun _ : Fin n => z0) hl)
    have ht1 : π₁.tail l 0 = t ⟨l, hl⟩ 0 := by simp [π₁, Choices.choiceFam, Choices.mk, hl]
    have ht2 : π₂.tail l 0 = shiftEquiv1 Pa.J (a ⟨l, hl⟩).1 (t ⟨l, hl⟩ 0) := by
      simp only [π₂, Choices.choiceFam, Choices.mk, dite_eq_left hl]
      rfl
    change frac Pa.J (π₁.θ l h).1 (π₁.tail l 0) = frac 0 (π₂.θ l h).1 (π₂.tail l 0)
    rw [h1, h2, ht1, ht2]
    have hfr1 : Int.fract (t ⟨l, hl⟩ 0) = t ⟨l, hl⟩ 0 := Int.fract_eq_self.2 (ht ⟨l, hl⟩ 0)
    have hfr2 : Int.fract (shiftEquiv1 Pa.J (a ⟨l, hl⟩).1 (t ⟨l, hl⟩ 0)) =
        shiftEquiv1 Pa.J (a ⟨l, hl⟩).1 (t ⟨l, hl⟩ 0) :=
      Int.fract_eq_self.2 (shiftEquiv1_mem_Ico Pa.J (a ⟨l, hl⟩).1 (ht ⟨l, hl⟩ 0))
    unfold frac
    rw [hfr1, hfr2]
    simp [z0, shiftEquiv1]
  · intro l hl h c v
    unfold Proc.rootY
    congr 1
    congr 1
    have h1 : (π₁.θ l h).2.1 = (a ⟨l, hl⟩).2 := congrArg Prod.snd (Choices.scl_of_lt a hl)
    have h2 : (π₂.θ l h).2.1 = z0.2 := congrArg Prod.snd (Choices.scl_of_lt (fun _ : Fin n => z0) hl)
    have ht1 : π₁.tail l 1 = t ⟨l, hl⟩ 1 := by simp [π₁, Choices.choiceFam, Choices.mk, hl]
    have ht2 : π₂.tail l 1 = shiftEquiv1 Pa.J (a ⟨l, hl⟩).2 (t ⟨l, hl⟩ 1) := by
      simp only [π₂, Choices.choiceFam, Choices.mk, dite_eq_left hl]
      rfl
    change frac Pa.J (π₁.θ l h).2.1 (π₁.tail l 1) = frac 0 (π₂.θ l h).2.1 (π₂.tail l 1)
    rw [h1, h2, ht1, ht2]
    have hfr1 : Int.fract (t ⟨l, hl⟩ 1) = t ⟨l, hl⟩ 1 := Int.fract_eq_self.2 (ht ⟨l, hl⟩ 1)
    have hfr2 : Int.fract (shiftEquiv1 Pa.J (a ⟨l, hl⟩).2 (t ⟨l, hl⟩ 1)) =
        shiftEquiv1 Pa.J (a ⟨l, hl⟩).2 (t ⟨l, hl⟩ 1) :=
      Int.fract_eq_self.2 (shiftEquiv1_mem_Ico Pa.J (a ⟨l, hl⟩).2 (ht ⟨l, hl⟩ 1))
    unfold frac
    rw [hfr1, hfr2]
    simp [z0, shiftEquiv1]
  · intro l hl h
    rfl

theorem Hsum_length_eq (M : TreeModel) (σ : SegPar) (Pa : Params)
    {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (hle : n₁ ≤ n₂)
    (hA : 1 ≤ Pa.A) (hJ : Pa.J = 0)
    (hn1 : ∀ g, (pth M σ g).nM < bM σ.o σ.K n₁)
    (d : Fin n₂ → Fin Pa.nR) (t : Tail n₂) :
    Packing.Hsum (hyp_A (fam M σ { Pa with tail := fun l => if h : l < n₂ then t ⟨l, h⟩ else 0 } n₂
      (d, fun _ => (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩))) rfl hA) n₂ =
    Packing.Hsum (hyp_A (fam M σ { Pa with tail := fun l => if h : l < n₁ then tailProj hle t ⟨l, h⟩ else 0 } n₁
      (fun l => d ⟨l.1, lt_of_lt_of_le l.2 hle⟩, fun _ => (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩))) rfl hA) n₁ := by
  have _ := hJ
  let z0 : Choices.Shift Pa.J := (⟨0, Nat.two_pow_pos Pa.J⟩, ⟨0, Nat.two_pow_pos Pa.J⟩)
  set π₁ := fam M σ { Pa with tail := fun l => if h : l < n₂ then t ⟨l, h⟩ else 0 } n₂
    (d, fun _ => z0)
  set π₂ := fam M σ { Pa with tail := fun l => if h : l < n₁ then tailProj hle t ⟨l, h⟩ else 0 } n₁
    (fun l => d ⟨l.1, lt_of_lt_of_le l.2 hle⟩, fun _ => z0)
  have hH₁ : π₁.Hyp := hyp_A π₁ rfl hA
  have hH₂ : π₂.Hyp := hyp_A π₂ rfl hA
  have htrunc : Packing.Hsum hH₁ n₂ = Packing.Hsum hH₁ n₁ := by
    unfold Packing.Hsum Packing.Ex
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    symm
    refine Finset.sum_subset (Finset.range_mono hle) fun l hl2 hl1 => ?_
    rw [mem_range] at hl1 hl2
    have hge : n₁ ≤ l := not_lt.1 hl1
    have hnot_sel : ¬ π₁.selected l g := by
      intro hsel
      have hS := ((sel_iff_A π₁ rfl l g).1 hsel).2
      have hlt : (pth M σ g).nM < bM σ.o σ.K (l + 1) :=
        lt_of_lt_of_le (hn1 g) (bM_le_of_le σ.o σ.K (by omega))
      have hdpt : dpt M σ (l + 1) g = M.stop g := dpt_eq_stop hlt
      have hlt_stop : dpt M σ (l + 1) g < (pth M σ g).n := hS.1
      rw [hdpt] at hlt_stop
      exact lt_irrefl _ hlt_stop
    exact ite_eq_right (fun hr => hnot_sel hr.1)
  rw [htrunc]
  refine (proc_congr_upto π₁ π₂ hH₁ hH₂ n₁ rfl rfl rfl rfl rfl rfl ?_ ?_ ?_).2
  · intro l hl h
    have hl2 : l < n₂ := lt_of_lt_of_le hl hle
    unfold Proc.rootX
    have h1 : (π₁.θ l h).1 = z0.1 := congrArg Prod.fst (Choices.scl_of_lt (fun _ : Fin n₂ => z0) hl2)
    have h2 : (π₂.θ l h).1 = z0.1 := congrArg Prod.fst (Choices.scl_of_lt (fun _ : Fin n₁ => z0) hl)
    have ht1 : π₁.tail l 0 = t ⟨l, hl2⟩ 0 := by simp [π₁, Choices.choiceFam, Choices.mk, hl2]
    have ht2 : π₂.tail l 0 = t ⟨l, hl2⟩ 0 := by
      simp [π₂, Choices.choiceFam, Choices.mk, hl, tailProj]
    rw [h1, h2, ht1, ht2]
    rfl
  · intro l hl h c v
    have hl2 : l < n₂ := lt_of_lt_of_le hl hle
    unfold Proc.rootY
    have h1 : (π₁.θ l h).2.1 = z0.2 := congrArg Prod.snd (Choices.scl_of_lt (fun _ : Fin n₂ => z0) hl2)
    have h2 : (π₂.θ l h).2.1 = z0.2 := congrArg Prod.snd (Choices.scl_of_lt (fun _ : Fin n₁ => z0) hl)
    have ht1 : π₁.tail l 1 = t ⟨l, hl2⟩ 1 := by simp [π₁, Choices.choiceFam, Choices.mk, hl2]
    have ht2 : π₂.tail l 1 = t ⟨l, hl2⟩ 1 := by
      simp [π₂, Choices.choiceFam, Choices.mk, hl, tailProj]
    rw [h1, h2, ht1, ht2]
    rfl
  · intro l hl h
    have hl2 : l < n₂ := lt_of_lt_of_le hl hle
    unfold Proc.scale
    have h1 : (π₁.θ l h).2.2 = d ⟨l, hl2⟩ := Choices.scl_of_lt d hl2
    have h2 : (π₂.θ l h).2.2 = d ⟨l, hl2⟩ :=
      Choices.scl_of_lt (fun l' : Fin n₁ => d ⟨l'.1, lt_of_lt_of_le l'.2 hle⟩) hl
    rw [h1, h2]
    rfl

end Prop3_8
end Halving
