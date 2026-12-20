module

public import Halving.Rectangles.Prob

@[expose] public section

set_option linter.unusedSectionVars false

namespace Halving
namespace Rectangles

open Finset

structure Tree (X : Type*) [Fintype X] [DecidableEq X] (C : Type*) [DecidableEq C] where
  σ : X → ℝ
  nonneg : ∀ x, 0 ≤ σ x
  total : ∑ x, σ x = 1
  cell : ℕ → X → C
  root : ∀ x y, cell 0 x = cell 0 y
  nest : ∀ j x y, cell (j + 1) x = cell (j + 1) y → cell j x = cell j y
  sep : ∀ x y, x ≠ y → ∃ j, cell j x ≠ cell j y
  four : ∀ j x, ((univ.filter (fun y => cell j y = cell j x)).image (cell (j + 1))).card ≤ 4

namespace Tree

variable {X : Type*} [Fintype X] [DecidableEq X] {C : Type*} [DecidableEq C] (T : Tree X C)

def node (j : ℕ) (x : X) : Finset X := univ.filter (fun y => T.cell j y = T.cell j x)

noncomputable def mass (j : ℕ) (x : X) : ℝ := ∑ y ∈ T.node j x, T.σ y

variable {T}

theorem mem_node {j : ℕ} {x y : X} : y ∈ T.node j x ↔ T.cell j y = T.cell j x := by
  simp [node]

theorem self_mem_node (j : ℕ) (x : X) : x ∈ T.node j x := mem_node.2 rfl

theorem cell_le {j k : ℕ} (h : j ≤ k) {x y : X} (hxy : T.cell k x = T.cell k y) :
    T.cell j x = T.cell j y := by
  induction k, h using Nat.le_induction with
  | base => exact hxy
  | succ k _ ih => exact ih (T.nest k x y hxy)

theorem node_congr {j : ℕ} {x y : X} (h : T.cell j x = T.cell j y) : T.node j x = T.node j y := by
  ext z; simp only [mem_node, h]

theorem node_eq_of_mem {j : ℕ} {x y : X} (h : y ∈ T.node j x) : T.node j y = T.node j x :=
  node_congr (mem_node.1 h)

theorem node_mono {j k : ℕ} (h : j ≤ k) (x : X) : T.node k x ⊆ T.node j x := by
  intro z hz; exact mem_node.2 (cell_le h (mem_node.1 hz))

theorem mass_nonneg (j : ℕ) (x : X) : 0 ≤ T.mass j x := sum_nonneg fun y _ => T.nonneg y

theorem mass_congr {j : ℕ} {x y : X} (h : T.cell j x = T.cell j y) : T.mass j x = T.mass j y := by
  unfold mass; rw [node_congr h]

theorem mass_anti {j k : ℕ} (h : j ≤ k) (x : X) : T.mass k x ≤ T.mass j x :=
  sum_le_sum_of_subset_of_nonneg (node_mono h x) (fun y _ _ => T.nonneg y)

theorem mass_eq_massOf (j : ℕ) (x : X) : T.mass j x = massOf T.σ (T.cell j) (T.cell j x) := rfl

variable (T)

theorem exists_level_singleton : ∃ J, ∀ j, J ≤ j → ∀ x, T.node j x = {x} := by
  have : ∀ p : X × X, ∃ j, p.1 ≠ p.2 → T.cell j p.1 ≠ T.cell j p.2 := by
    intro p
    by_cases h : p.1 = p.2
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨j, hj⟩ := T.sep p.1 p.2 h
      exact ⟨j, fun _ => hj⟩
  choose f hf using this
  refine ⟨univ.sup f, fun j hj x => ?_⟩
  ext y
  simp only [mem_node, mem_singleton]
  constructor
  · intro hy
    by_contra hne
    have hle : f (y, x) ≤ j := le_trans (le_sup (mem_univ _)) hj
    exact hf (y, x) hne (cell_le hle hy)
  · rintro rfl; rfl

def Stops (D : ℝ) (j : ℕ) (x : X) : Prop :=
  T.mass j x ≤ (2 : ℝ) ^ (-D) ∨ (T.node j x).card ≤ 1

theorem exists_stops (D : ℝ) (x : X) : ∃ j, T.Stops D j x := by
  obtain ⟨J, hJ⟩ := T.exists_level_singleton
  exact ⟨J, Or.inr (by rw [hJ J le_rfl x, card_singleton])⟩

open Classical in
noncomputable def leafLevel (D : ℝ) (x : X) : ℕ := Nat.find (T.exists_stops D x)

noncomputable def leaf (D : ℝ) (x : X) : Finset X := T.node (T.leafLevel D x) x

variable {T}

theorem stops_leafLevel (D : ℝ) (x : X) : T.Stops D (T.leafLevel D x) x := by
  classical
  exact Nat.find_spec (T.exists_stops D x)

theorem not_stops_of_lt {D : ℝ} {x : X} {j : ℕ} (h : j < T.leafLevel D x) : ¬ T.Stops D j x := by
  classical
  exact Nat.find_min (T.exists_stops D x) h
theorem stops_congr {D : ℝ} {j : ℕ} {x y : X} (h : T.cell j x = T.cell j y) :
    T.Stops D j x ↔ T.Stops D j y := by
  unfold Stops; rw [mass_congr h, node_congr h]
theorem leafLevel_eq_of_mem {D : ℝ} {x y : X} (h : y ∈ T.leaf D x) :
    T.leafLevel D y = T.leafLevel D x := by
  classical
  have hc : ∀ j ≤ T.leafLevel D x, T.cell j y = T.cell j x := fun j hj =>
    cell_le hj (mem_node.1 h)
  apply le_antisymm
  · exact Nat.find_min' _ ((stops_congr (hc _ le_rfl)).2 (stops_leafLevel D x))
  · by_contra hlt
    rw [not_le] at hlt
    exact not_stops_of_lt hlt ((stops_congr (hc _ hlt.le)).1 (stops_leafLevel D y))

theorem leaf_eq_of_mem {D : ℝ} {x y : X} (h : y ∈ T.leaf D x) : T.leaf D y = T.leaf D x := by
  unfold leaf
  rw [leafLevel_eq_of_mem h]
  exact node_eq_of_mem h

theorem self_mem_leaf (D : ℝ) (x : X) : x ∈ T.leaf D x := self_mem_node _ _

theorem leaf_disjoint {D : ℝ} {x y : X} (h : T.leaf D x ≠ T.leaf D y) :
    Disjoint (T.leaf D x) (T.leaf D y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact h ((leaf_eq_of_mem hzx).symm.trans (leaf_eq_of_mem hzy))

variable (T)

theorem sum_children (k : ℕ) (y : X) :
    ∑ a ∈ (T.node k y).image (T.cell (k + 1)), massOf T.σ (T.cell (k + 1)) a = T.mass k y := by
  rw [sum_massOf_eq]
  unfold mass
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨w, hw, hwz⟩
    exact mem_node.2 ((T.nest k w z hwz).symm.trans (mem_node.1 hw))
  · intro hz; exact ⟨z, hz, rfl⟩

theorem exists_quarter (k : ℕ) (y : X) : ∃ p ∈ T.node k y, T.mass k y ≤ 4 * T.mass (k + 1) p := by
  by_contra hcon
  push Not at hcon
  have hne : ((T.node k y).image (T.cell (k + 1))).Nonempty :=
    (Finset.image_nonempty).2 ⟨y, self_mem_node k y⟩
  have hlt : ∑ a ∈ (T.node k y).image (T.cell (k + 1)), massOf T.σ (T.cell (k + 1)) a
      < ∑ a ∈ (T.node k y).image (T.cell (k + 1)), T.mass k y / 4 := by
    apply sum_lt_sum_of_nonempty hne
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
    have := hcon p hp
    rw [← mass_eq_massOf]
    linarith
  rw [T.sum_children, sum_const, nsmul_eq_mul] at hlt
  have hcard : (((T.node k y).image (T.cell (k + 1))).card : ℝ) ≤ 4 := by
    have := T.four k y
    exact_mod_cast this
  have := mass_nonneg (T := T) k y
  nlinarith

theorem card_image_desc_le (j : ℕ) (x : X) (b : ℕ) :
    ((T.node j x).image (T.cell (j + b))).card ≤ 4 ^ b := by
  induction b with
  | zero =>
    simp only [add_zero, pow_zero]
    rw [card_le_one]
    intro a ha a' ha'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
    obtain ⟨y', hy', rfl⟩ := mem_image.1 ha'
    exact (mem_node.1 hy).trans (mem_node.1 hy').symm
  | succ b ih =>
    have hsub : (T.node j x).image (T.cell (j + (b + 1))) ⊆
        ((T.node j x).image (T.cell (j + b))).biUnion
          (fun a => (univ.filter (fun z => T.cell (j + b) z = a)).image (T.cell (j + b + 1))) := by
      intro c hc
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
      rw [mem_biUnion]
      refine ⟨T.cell (j + b) y, mem_image_of_mem _ hy, ?_⟩
      exact mem_image.2 ⟨y, by simp, rfl⟩
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ((T.node j x).image (T.cell (j + b))).card * 4 := by
          apply card_biUnion_le_card_mul
          intro a ha
          obtain ⟨y, _, rfl⟩ := mem_image.1 ha
          exact T.four (j + b) y
      _ ≤ 4 ^ b * 4 := Nat.mul_le_mul_right 4 ih
      _ = 4 ^ (b + 1) := by ring

def Heavy (D : ℝ) (j : ℕ) (x : X) : Prop := (2 : ℝ) ^ (-D) < T.mass j x

def IsTip (D : ℝ) (j : ℕ) (x : X) : Prop :=
  T.Heavy D j x ∧ ((T.node j x).card ≤ 1 ∨ ∀ y ∈ T.node j x, ¬ T.Heavy D (j + 1) y)

variable {T}

theorem heavy_congr {D : ℝ} {j : ℕ} {x y : X} (h : T.cell j x = T.cell j y) :
    T.Heavy D j x ↔ T.Heavy D j y := by
  unfold Heavy; rw [mass_congr h]

theorem isTip_congr {D : ℝ} {j : ℕ} {x y : X} (h : T.cell j x = T.cell j y) :
    T.IsTip D j x ↔ T.IsTip D j y := by
  unfold IsTip; rw [heavy_congr h, node_congr h]

variable (T)

theorem exists_singleton_level : ∃ J, ∀ x, (T.node J x).card ≤ 1 := by
  obtain ⟨J, hJ⟩ := T.exists_level_singleton
  exact ⟨J, fun x => by rw [hJ J le_rfl x, card_singleton]⟩

open Classical in
noncomputable def singDepth : ℕ := Nat.find T.exists_singleton_level

theorem card_node_singDepth (x : X) : (T.node T.singDepth x).card ≤ 1 := by
  classical
  exact Nat.find_spec T.exists_singleton_level x

theorem card_node_of_singDepth_le {j : ℕ} (hj : T.singDepth ≤ j) (x : X) :
    (T.node j x).card ≤ 1 :=
  le_trans (card_le_card (node_mono hj x)) (T.card_node_singDepth x)

def NonTermHeavy (D : ℝ) (j : ℕ) (a : C) : Prop :=
  ∃ x, T.cell j x = a ∧ T.Heavy D j x ∧ ¬ T.IsTip D j x

theorem lt_singDepth_of_nonTermHeavy {D : ℝ} {j : ℕ} {a : C} (h : T.NonTermHeavy D j a) :
    j < T.singDepth := by
  obtain ⟨x, _, hH, hnt⟩ := h
  by_contra hle
  rw [not_lt] at hle
  exact hnt ⟨hH, Or.inl (T.card_node_of_singDepth_le hle x)⟩

theorem exists_heavyChild {D : ℝ} {j : ℕ} {a : C} (h : T.NonTermHeavy D j a) :
    ∃ c, ∃ y, T.cell j y = a ∧ T.cell (j + 1) y = c ∧ T.Heavy D (j + 1) y := by
  obtain ⟨x, hxa, hH, hnt⟩ := h
  have h1 : ¬ ((T.node j x).card ≤ 1 ∨ ∀ y ∈ T.node j x, ¬ T.Heavy D (j + 1) y) :=
    fun h' => hnt ⟨hH, h'⟩
  rw [not_or] at h1
  have hex := h1.2
  simp only [not_forall, not_not, exists_prop] at hex
  obtain ⟨y, hy, hyH⟩ := hex
  exact ⟨T.cell (j + 1) y, y, (mem_node.1 hy).trans hxa, rfl, hyH⟩

open Classical in
noncomputable def heavyChild (D : ℝ) (j : ℕ) (a : C) : C :=
  if h : ∃ c, ∃ y, T.cell j y = a ∧ T.cell (j + 1) y = c ∧ T.Heavy D (j + 1) y then
    h.choose
  else a

theorem heavyChild_spec {D : ℝ} {j : ℕ} {a : C} (h : T.NonTermHeavy D j a) :
    ∃ y, T.cell j y = a ∧ T.cell (j + 1) y = T.heavyChild D j a ∧ T.Heavy D (j + 1) y := by
  have hex := T.exists_heavyChild h
  unfold heavyChild
  rw [dite_eq_left hex]
  exact hex.choose_spec

open Classical in
noncomputable def walkTipFuel (D : ℝ) : ℕ → ℕ → C → ℕ × C
  | 0, j, a => (j, a)
  | fuel + 1, j, a =>
    if T.NonTermHeavy D j a then walkTipFuel D fuel (j + 1) (T.heavyChild D j a) else (j, a)

noncomputable def tipCell (D : ℝ) (j : ℕ) (a : C) : ℕ × C :=
  T.walkTipFuel D (T.singDepth - j) j a

theorem walkTipFuel_of_not_nonTermHeavy {D : ℝ} (fuel j : ℕ) {a : C}
    (h : ¬ T.NonTermHeavy D j a) : T.walkTipFuel D fuel j a = (j, a) := by
  cases fuel with
  | zero => rfl
  | succ fuel => rw [walkTipFuel, ite_eq_right h]

theorem tipCell_of_not_nonTermHeavy {D : ℝ} {j : ℕ} {a : C} (h : ¬ T.NonTermHeavy D j a) :
    T.tipCell D j a = (j, a) :=
  T.walkTipFuel_of_not_nonTermHeavy (T.singDepth - j) j h

theorem not_nonTermHeavy_of_isTip {D : ℝ} {j : ℕ} {x : X} (h : T.IsTip D j x) :
    ¬ T.NonTermHeavy D j (T.cell j x) := by
  rintro ⟨y, hy, _, hnt⟩
  exact hnt ((isTip_congr hy).2 h)

theorem tipCell_step {D : ℝ} {j : ℕ} {a : C} (h : T.NonTermHeavy D j a) :
    T.tipCell D j a = T.tipCell D (j + 1) (T.heavyChild D j a) := by
  have hlt := T.lt_singDepth_of_nonTermHeavy h
  unfold tipCell
  rw [show T.singDepth - j = (T.singDepth - (j + 1)) + 1 by omega]
  rw [walkTipFuel, ite_eq_left h]

theorem tipCell_spec (D : ℝ) (j : ℕ) (x : X) (hH : T.Heavy D j x) :
    ∃ y, j ≤ (T.tipCell D j (T.cell j x)).1 ∧
      T.cell j y = T.cell j x ∧
      T.cell (T.tipCell D j (T.cell j x)).1 y = (T.tipCell D j (T.cell j x)).2 ∧
      T.IsTip D (T.tipCell D j (T.cell j x)).1 y := by
  suffices H : ∀ m j x, T.singDepth - j = m → T.Heavy D j x →
      ∃ y, j ≤ (T.tipCell D j (T.cell j x)).1 ∧
        T.cell j y = T.cell j x ∧
        T.cell (T.tipCell D j (T.cell j x)).1 y = (T.tipCell D j (T.cell j x)).2 ∧
        T.IsTip D (T.tipCell D j (T.cell j x)).1 y from
    H (T.singDepth - j) j x rfl hH
  intro m
  induction m with
  | zero =>
    intro j x hjm hH
    have hcard : (T.node j x).card ≤ 1 := T.card_node_of_singDepth_le (by omega) x
    have htip : T.IsTip D j x := ⟨hH, Or.inl hcard⟩
    rw [T.tipCell_of_not_nonTermHeavy (T.not_nonTermHeavy_of_isTip htip)]
    exact ⟨x, le_rfl, rfl, rfl, htip⟩
  | succ m ih =>
    intro j x hjm hH
    by_cases htip : T.IsTip D j x
    · rw [T.tipCell_of_not_nonTermHeavy (T.not_nonTermHeavy_of_isTip htip)]
      exact ⟨x, le_rfl, rfl, rfl, htip⟩
    · have hnt : T.NonTermHeavy D j (T.cell j x) := ⟨x, rfl, hH, htip⟩
      obtain ⟨z, hzj, hzc, hzH⟩ := T.heavyChild_spec hnt
      obtain ⟨y, hk, hyz, hyb, hytip⟩ := ih (j + 1) z (by omega) hzH
      rw [T.tipCell_step hnt, ← hzc]
      exact ⟨y, by omega, (T.nest j y z hyz).trans hzj, hyb, hytip⟩

def CtrSpec (k : ℕ) (a : C) (p : X) : Prop :=
  T.cell k p = a ∧
    (∀ q, T.cell k q = a → T.mass (k + 1) q ≤ T.mass (k + 1) p) ∧
    (0 < massOf T.σ (T.cell k) a → 0 < T.σ p)

theorem exists_ctrSpec (k : ℕ) (y : X) : ∃ p, T.CtrSpec k (T.cell k y) p := by
  have hne : (T.node k y).Nonempty := ⟨y, self_mem_node k y⟩
  obtain ⟨p, hp, hmax⟩ := exists_max_image (T.node k y) (T.mass (k + 1)) hne
  by_cases hpos : 0 < T.mass k y
  · obtain ⟨q, hq, hq4⟩ := T.exists_quarter k y
    have hppos : 0 < T.mass (k + 1) p := by
      have := hmax q hq
      linarith
    have hsumne : ∑ z ∈ T.node (k + 1) p, T.σ z ≠ 0 := hppos.ne'
    obtain ⟨p', hp', hσne⟩ := exists_ne_zero_of_sum_ne_zero hsumne
    have hσpos : 0 < T.σ p' := lt_of_le_of_ne (T.nonneg p') (Ne.symm hσne)
    have hcell1 : T.cell (k + 1) p' = T.cell (k + 1) p := mem_node.1 hp'
    have hcell0 : T.cell k p' = T.cell k y := (T.nest k p' p hcell1).trans (mem_node.1 hp)
    refine ⟨p', hcell0, ?_, fun _ => hσpos⟩
    intro z hz
    rw [mass_congr hcell1]
    exact hmax z (mem_node.2 hz)
  · refine ⟨p, mem_node.1 hp, fun z hz => hmax z (mem_node.2 hz), ?_⟩
    intro hm
    rw [← mass_eq_massOf] at hm
    exact absurd hm hpos

theorem ctrSpec_quarter {k : ℕ} {y p : X} (h : T.CtrSpec k (T.cell k y) p) :
    T.mass k y ≤ 4 * T.mass (k + 1) p := by
  obtain ⟨q, hq, h4⟩ := T.exists_quarter k y
  have hle := h.2.1 q (mem_node.1 hq)
  linarith

variable [Nonempty X]

open Classical in
noncomputable def ctrOf (k : ℕ) (a : C) : X :=
  if h : ∃ p, T.CtrSpec k a p then h.choose else Classical.arbitrary X

noncomputable def cen (D : ℝ) (j : ℕ) (a : C) : X :=
  T.ctrOf (T.tipCell D j a).1 (T.tipCell D j a).2

theorem ctrOf_spec (k : ℕ) (y : X) : T.CtrSpec k (T.cell k y) (T.ctrOf k (T.cell k y)) := by
  have h := T.exists_ctrSpec k y
  unfold ctrOf; rw [dite_eq_left h]; exact h.choose_spec

theorem cen_step {D : ℝ} {j : ℕ} {a : C} (h : T.NonTermHeavy D j a) :
    T.cen D j a = T.cen D (j + 1) (T.heavyChild D j a) := by
  unfold cen
  rw [T.tipCell_step h]

theorem cen_of_isTip {D : ℝ} {j : ℕ} {x : X} (h : T.IsTip D j x) :
    T.cen D j (T.cell j x) = T.ctrOf j (T.cell j x) := by
  unfold cen
  rw [T.tipCell_of_not_nonTermHeavy (T.not_nonTermHeavy_of_isTip h)]

theorem center_mem_parent (D : ℝ) (j : ℕ) (x : X) (hH : T.Heavy D j x) :
    T.cen D j (T.cell j x) ∈ T.node j x := by
  obtain ⟨y, hk, hyj, hyb, _⟩ := T.tipCell_spec D j x hH
  have hc := T.ctrOf_spec (T.tipCell D j (T.cell j x)).1 y
  apply mem_node.2
  unfold cen
  rw [← hyb]
  exact (cell_le hk hc.1).trans hyj

theorem center_child_heavy (D : ℝ) (j : ℕ) (x : X) (hH : T.Heavy D j x)
    (_hcard : 1 < (T.node j x).card) :
    (2 : ℝ) ^ (-D) / 4 < T.mass (j + 1) (T.cen D j (T.cell j x)) := by
  by_cases hxt : T.IsTip D j x
  · rw [T.cen_of_isTip hxt]
    have hq := T.ctrSpec_quarter (T.ctrOf_spec j x)
    unfold Heavy at hH
    linarith
  · have hnt : T.NonTermHeavy D j (T.cell j x) := ⟨x, rfl, hH, hxt⟩
    rw [T.cen_step hnt]
    obtain ⟨y, _, hyc, hyH⟩ := T.heavyChild_spec hnt
    rw [← hyc]
    have hmem := T.center_mem_parent D (j + 1) y hyH
    rw [mass_congr (mem_node.1 hmem)]
    unfold Heavy at hyH
    have : (0 : ℝ) < (2 : ℝ) ^ (-D) := Real.rpow_pos_of_pos (by norm_num) _
    linarith

theorem center_not_mem_leaf (D CD : ℝ) (hCD : D + 2 ≤ CD) (j : ℕ) (x : X)
    (hlev : T.leafLevel D x = j + 1) (hlight : T.mass (j + 1) x < (2 : ℝ) ^ (-CD)) :
    T.Heavy D j x ∧ T.cen D j (T.cell j x) ∈ T.node j x ∧
      T.cen D j (T.cell j x) ∉ T.node (j + 1) x := by
  have hns : ¬ T.Stops D j x := not_stops_of_lt (by omega)
  unfold Stops at hns
  rw [not_or, not_le, not_le] at hns
  have hH : T.Heavy D j x := hns.1
  refine ⟨hH, T.center_mem_parent D j x hH, ?_⟩
  intro hmem
  have h1 := T.center_child_heavy D j x hH hns.2
  rw [mass_congr (mem_node.1 hmem)] at h1
  have h2 : (2 : ℝ) ^ (-CD) ≤ (2 : ℝ) ^ (-D) / 4 := by
    rw [show (2 : ℝ) ^ (-D) / 4 = (2 : ℝ) ^ (-D - 2) by
      rw [Real.rpow_sub (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

open Classical in
theorem card_leaves_per_center_le (D : ℝ) (j : ℕ) (c : X) :
    ((univ.filter (fun x => T.Heavy D j x ∧ T.cen D j (T.cell j x) = c)).image
      (T.cell (j + 1))).card ≤ 4 := by
  refine le_trans (card_le_card (image_subset_image ?_)) (T.four j c)
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx
  have := T.center_mem_parent D j x hx.1
  rw [hx.2] at this
  exact mem_node.2 (mem_node.1 this).symm

theorem tips_disjoint (D : ℝ) (k k' : ℕ) (y y' : X) (ht : T.IsTip D k y) (ht' : T.IsTip D k' y')
    (hne : T.ctrOf k (T.cell k y) ≠ T.ctrOf k' (T.cell k' y')) (hkk : k ≤ k') :
    Disjoint (T.node k y) (T.node k' y') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have e1 : T.cell k' z = T.cell k' y' := mem_node.1 hz'
  have e2 : T.cell k y' = T.cell k y := (cell_le hkk e1).symm.trans (mem_node.1 hz)
  rcases Nat.lt_or_ge k k' with hlt | hge
  · have hy' : y' ∈ T.node k y := mem_node.2 e2
    rcases ht.2 with hcard | hchild
    · have hsing : T.node k y = {y} := by
        apply eq_singleton_iff_unique_mem.2
        exact ⟨self_mem_node k y, fun w hw =>
          card_le_one.1 hcard w hw y (self_mem_node k y)⟩
      have hyy : y' = y := by rw [hsing] at hy'; exact mem_singleton.1 hy'
      obtain ⟨c1, _⟩ := T.ctrOf_spec k y
      obtain ⟨c1', _⟩ := T.ctrOf_spec k' y'
      have hc : T.ctrOf k (T.cell k y) = y := by
        have : T.ctrOf k (T.cell k y) ∈ T.node k y := mem_node.2 c1
        rw [hsing] at this; exact mem_singleton.1 this
      have hc' : T.ctrOf k' (T.cell k' y') = y := by
        have h1 : T.ctrOf k' (T.cell k' y') ∈ T.node k' y' := mem_node.2 c1'
        have h2 := node_mono (T := T) (le_of_lt hlt) y' h1
        rw [node_eq_of_mem hy', hsing] at h2
        exact mem_singleton.1 h2
      exact hne (hc.trans hc'.symm)
    · have h1 := hchild y' hy'
      unfold Heavy at h1
      rw [not_lt] at h1
      have h2 := mass_anti (T := T) (show k + 1 ≤ k' by omega) y'
      have h3 := ht'.1
      unfold Heavy at h3
      linarith
  · have hk : k = k' := le_antisymm hkk hge
    subst hk
    exact hne (by rw [e2])

theorem card_centers_lt (D : ℝ) (F : Finset X)
    (hF : ∀ c ∈ F, ∃ j x, T.Heavy D j x ∧ T.cen D j (T.cell j x) = c) :
    (F.card : ℝ) < (2 : ℝ) ^ D := by
  rcases F.eq_empty_or_nonempty with hE | hne
  · rw [hE, card_empty, Nat.cast_zero]; exact Real.rpow_pos_of_pos (by norm_num) _
  choose! jj xx hH hc using hF
  have hty : ∀ c ∈ F, ∃ y, T.cell (T.tipCell D (jj c) (T.cell (jj c) (xx c))).1 y =
      (T.tipCell D (jj c) (T.cell (jj c) (xx c))).2 ∧
      T.IsTip D (T.tipCell D (jj c) (T.cell (jj c) (xx c))).1 y := by
    intro c hcF
    obtain ⟨y, _, _, hyb, hytip⟩ := T.tipCell_spec D (jj c) (xx c) (hH c hcF)
    exact ⟨y, hyb, hytip⟩
  choose! yy hyb htip using hty
  set kk : X → ℕ := fun c => (T.tipCell D (jj c) (T.cell (jj c) (xx c))).1
  have hceq : ∀ c ∈ F, T.ctrOf (kk c) (T.cell (kk c) (yy c)) = c := by
    intro c hcF
    rw [hyb c hcF]
    exact hc c hcF
  have hdisj : ∀ c ∈ F, ∀ c' ∈ F, c ≠ c' →
      Disjoint (T.node (kk c) (yy c)) (T.node (kk c') (yy c')) := by
    intro c hcF c' hc'F hne'
    have hne2 : T.ctrOf (kk c) (T.cell (kk c) (yy c))
        ≠ T.ctrOf (kk c') (T.cell (kk c') (yy c')) := by
      rw [hceq c hcF, hceq c' hc'F]; exact hne'
    rcases le_total (kk c) (kk c') with hle | hle
    · exact T.tips_disjoint D _ _ _ _ (htip c hcF) (htip c' hc'F) hne2 hle
    · exact (T.tips_disjoint D _ _ _ _ (htip c' hc'F) (htip c hcF) (Ne.symm hne2) hle).symm
  have hsum : ∑ c ∈ F, ∑ z ∈ T.node (kk c) (yy c), T.σ z ≤ 1 := by
    rw [← sum_biUnion (fun c hc' c' hc'' h => hdisj c hc' c' hc'' h)]
    calc _ ≤ ∑ z, T.σ z := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun z _ _ => T.nonneg z)
      _ = 1 := T.total
  have hlt : ∑ c ∈ F, (2 : ℝ) ^ (-D) < ∑ c ∈ F, ∑ z ∈ T.node (kk c) (yy c), T.σ z :=
    sum_lt_sum_of_nonempty hne fun c hcF => (htip c hcF).1
  rw [sum_const, nsmul_eq_mul] at hlt
  have h2 : (0 : ℝ) < (2 : ℝ) ^ D := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_neg (by norm_num)] at hlt
  have : (F.card : ℝ) * ((2 : ℝ) ^ D)⁻¹ < 1 := lt_of_lt_of_le hlt hsum
  rwa [← div_eq_mul_inv, div_lt_one h2] at this

theorem congr_up_to (T₁ T₂ : Tree X C) (K : ℕ) (D : ℝ)
    (hσ : T₁.σ = T₂.σ) (hcell : ∀ j ≤ K + 1, T₁.cell j = T₂.cell j)
    (hsing : ∀ x, (T₁.node K x).card ≤ 1) :
    (T₁.singDepth = T₂.singDepth ∧ T₁.singDepth ≤ K) ∧
    (∀ x, T₁.leafLevel D x = T₂.leafLevel D x ∧ T₁.leafLevel D x ≤ K) ∧
    (∀ j ≤ K, ∀ x, T₁.mass j x = T₂.mass j x) ∧
    (∀ j ≤ K, ∀ a, T₁.cen D j a = T₂.cen D j a) := by
  have hnode : ∀ j ≤ K + 1, ∀ x, T₁.node j x = T₂.node j x := by
    intro j hj x
    unfold node
    rw [hcell j hj]
  have hmass : ∀ j ≤ K + 1, ∀ x, T₁.mass j x = T₂.mass j x := by
    intro j hj x
    unfold mass
    rw [hnode j hj x, hσ]
  have hsing2 : ∀ x, (T₂.node K x).card ≤ 1 := by
    intro x
    rw [← hnode K (Nat.le_succ K) x]
    exact hsing x
  have hsd1K : T₁.singDepth ≤ K := by
    classical
    exact Nat.find_min' T₁.exists_singleton_level hsing
  have hsd2K : T₂.singDepth ≤ K := by
    classical
    exact Nat.find_min' T₂.exists_singleton_level hsing2
  have hsd : T₁.singDepth = T₂.singDepth := by
    classical
    apply le_antisymm
    · refine Nat.find_min' T₁.exists_singleton_level fun x => ?_
      rw [hnode T₂.singDepth (by omega) x]
      exact T₂.card_node_singDepth x
    · refine Nat.find_min' T₂.exists_singleton_level fun x => ?_
      rw [← hnode T₁.singDepth (by omega) x]
      exact T₁.card_node_singDepth x
  have hstops : ∀ j ≤ K + 1, ∀ x, T₁.Stops D j x ↔ T₂.Stops D j x := by
    intro j hj x
    unfold Stops
    rw [hmass j hj x, hnode j hj x]
  have hleaf : ∀ x, T₁.leafLevel D x = T₂.leafLevel D x ∧ T₁.leafLevel D x ≤ K := by
    intro x
    classical
    have h1K : T₁.leafLevel D x ≤ K := Nat.find_min' (T₁.exists_stops D x) (Or.inr (hsing x))
    have h2K : T₂.leafLevel D x ≤ K := Nat.find_min' (T₂.exists_stops D x) (Or.inr (hsing2 x))
    refine ⟨le_antisymm ?_ ?_, h1K⟩
    · exact Nat.find_min' (T₁.exists_stops D x)
        ((hstops _ (by omega) x).2 (stops_leafLevel D x))
    · exact Nat.find_min' (T₂.exists_stops D x)
        ((hstops _ (by omega) x).1 (stops_leafLevel D x))
  have hheavy : ∀ j ≤ K + 1, ∀ x, T₁.Heavy D j x ↔ T₂.Heavy D j x := by
    intro j hj x
    unfold Heavy
    rw [hmass j hj x]
  have htip : ∀ j ≤ K, ∀ x, T₁.IsTip D j x ↔ T₂.IsTip D j x := by
    intro j hj x
    unfold IsTip
    simp only [hheavy j (by omega) x, hnode j (by omega) x, hheavy (j + 1) (by omega)]
  have hnt : ∀ j ≤ K, ∀ a, T₁.NonTermHeavy D j a ↔ T₂.NonTermHeavy D j a := by
    intro j hj a
    unfold NonTermHeavy
    simp only [hcell j (by omega), hheavy j (by omega), htip j hj]
  have hhc : ∀ j ≤ K, ∀ a, T₁.heavyChild D j a = T₂.heavyChild D j a := by
    intro j hj a
    unfold heavyChild
    have haux : ∀ (P Q : C → Prop) {d1 : Decidable (∃ x, P x)}
        {d2 : Decidable (∃ x, Q x)}, P = Q →
        (@dite _ (∃ x, P x) d1 (fun h => h.choose) (fun _ => a)) =
        (@dite _ (∃ x, Q x) d2 (fun h => h.choose) (fun _ => a)) := by
      rintro P _ d1 d2 rfl
      cases Subsingleton.elim d1 d2
      rfl
    apply haux
    funext c
    exact propext (by simp only [hcell j (by omega), hcell (j + 1) (by omega),
      hheavy (j + 1) (by omega)])
  have hctr : ∀ k ≤ K, ∀ a, T₁.ctrOf k a = T₂.ctrOf k a := by
    intro k hk a
    unfold ctrOf
    have haux : ∀ (P Q : X → Prop) {d1 : Decidable (∃ x, P x)}
        {d2 : Decidable (∃ x, Q x)}, P = Q →
        (@dite _ (∃ x, P x) d1 (fun h => h.choose) (fun _ => Classical.arbitrary X)) =
        (@dite _ (∃ x, Q x) d2 (fun h => h.choose) (fun _ => Classical.arbitrary X)) := by
      rintro P _ d1 d2 rfl
      cases Subsingleton.elim d1 d2
      rfl
    apply haux
    funext p
    apply propext
    unfold CtrSpec
    simp only [hcell k (by omega), hmass (k + 1) (by omega), hσ]
  have hwalk : ∀ fuel j a, j + fuel ≤ K →
      T₁.walkTipFuel D fuel j a = T₂.walkTipFuel D fuel j a ∧
      (T₁.walkTipFuel D fuel j a).1 ≤ K := by
    intro fuel
    induction fuel with
    | zero =>
      intro j a hj
      dsimp [walkTipFuel]
      exact ⟨rfl, by omega⟩
    | succ fuel ih =>
      intro j a hj
      by_cases h1 : T₁.NonTermHeavy D j a
      · have h2 : T₂.NonTermHeavy D j a := (hnt j (by omega) a).1 h1
        rw [walkTipFuel, walkTipFuel, ite_eq_left h1, ite_eq_left h2, hhc j (by omega) a]
        exact ih (j + 1) (T₂.heavyChild D j a) (by omega)
      · have h2 : ¬ T₂.NonTermHeavy D j a := fun h => h1 ((hnt j (by omega) a).2 h)
        rw [walkTipFuel, walkTipFuel, ite_eq_right h1, ite_eq_right h2]
        exact ⟨rfl, by omega⟩
  have hcen : ∀ j ≤ K, ∀ a, T₁.cen D j a = T₂.cen D j a := by
    intro j hj a
    have ⟨htc, htcK⟩ := hwalk (T₁.singDepth - j) j a (by omega)
    have htipEq : T₁.tipCell D j a = T₂.tipCell D j a := by
      unfold tipCell
      rw [← hsd]
      exact htc
    unfold cen
    rw [hctr (T₁.tipCell D j a).1 htcK (T₁.tipCell D j a).2, htipEq]
  exact ⟨⟨hsd, hsd1K⟩, hleaf, fun j hj x => hmass j (by omega) x, hcen⟩

end Tree

theorem categories_le (C D : ℝ) (b0 : ℕ) (hC : 1 ≤ C) (hD : 0 ≤ D) (hb0 : 1 ≤ b0) :
    1 + (2 : ℝ) ^ (C * D) * 4 ^ b0 + 4 * (2 : ℝ) ^ D + 1
      ≤ (2 : ℝ) ^ (C * D + 2 * ((b0 : ℝ) + 1)) := by
  have hCD : (2 : ℝ) ^ D ≤ (2 : ℝ) ^ (C * D) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (C * D) := Real.one_le_rpow (by norm_num) (by nlinarith)
  have h6 : (6 : ℝ) ≤ 3 * 4 ^ b0 := by
    have : (4 : ℝ) ≤ 4 ^ b0 := by
      calc (4 : ℝ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ b0 := pow_le_pow_right₀ (by norm_num) hb0
    linarith
  have hR : (2 : ℝ) ^ (C * D + 2 * ((b0 : ℝ) + 1)) = (2 : ℝ) ^ (C * D) * 4 ^ (b0 + 1) := by
    rw [Real.rpow_add (by norm_num), show (2 : ℝ) * ((b0 : ℝ) + 1) = ((2 * (b0 + 1) : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast, pow_mul]
    norm_num
  rw [hR, pow_succ]
  nlinarith

noncomputable def dyadicCell (s ox oy wx wy : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℤ × ℤ :=
  (⌊(2 : ℝ) ^ j * (p.1 - ox) / wx⌋, ⌊(2 : ℝ) ^ j * ((p.2 - s * p.1) - oy) / wy⌋)

theorem floor_half (u : ℝ) (j : ℕ) : ⌊(2 : ℝ) ^ j * u⌋ = ⌊(2 : ℝ) ^ (j + 1) * u⌋ / 2 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, ← Int.floor_div_natCast]
  congr 1
  push_cast
  ring
theorem dyadicCell_nest (s ox oy wx wy : ℝ) (j : ℕ) (p q : ℝ × ℝ)
    (h : dyadicCell s ox oy wx wy (j + 1) p = dyadicCell s ox oy wx wy (j + 1) q) :
    dyadicCell s ox oy wx wy j p = dyadicCell s ox oy wx wy j q := by
  unfold dyadicCell at *
  simp only [Prod.mk.injEq] at h ⊢
  have e : ∀ (u : ℝ) (w : ℝ), ⌊(2 : ℝ) ^ j * u / w⌋ = ⌊(2 : ℝ) ^ (j + 1) * u / w⌋ / 2 := by
    intro u w
    rw [mul_div_assoc, mul_div_assoc]
    exact floor_half _ j
  rw [e, e, e (p.2 - s * p.1 - oy), e (q.2 - s * q.1 - oy), h.1, h.2]
  exact ⟨rfl, rfl⟩

theorem dyadicCell_children (s ox oy wx wy : ℝ) (j : ℕ) (p q : ℝ × ℝ)
    (h : dyadicCell s ox oy wx wy j q = dyadicCell s ox oy wx wy j p) :
    dyadicCell s ox oy wx wy (j + 1) q ∈
      ({0, 1} : Finset ℤ).image (fun e => 2 * (dyadicCell s ox oy wx wy j p).1 + e) ×ˢ
      ({0, 1} : Finset ℤ).image (fun e => 2 * (dyadicCell s ox oy wx wy j p).2 + e) := by
  have e : ∀ (u : ℝ) (w : ℝ), ⌊(2 : ℝ) ^ j * u / w⌋ = ⌊(2 : ℝ) ^ (j + 1) * u / w⌋ / 2 := by
    intro u w
    rw [mul_div_assoc, mul_div_assoc]
    exact floor_half _ j
  unfold dyadicCell at h ⊢
  simp only [Prod.mk.injEq] at h
  rw [e, e (q.2 - s * q.1 - oy)] at h
  simp only [mem_product, mem_image, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · omega
  · omega

noncomputable def dyadicTree {X : Type*} [Fintype X] [DecidableEq X] (pt : X → ℝ × ℝ)
    (hpt : Function.Injective pt) (σ : X → ℝ) (hσ : ∀ x, 0 ≤ σ x) (hσ1 : ∑ x, σ x = 1)
    (s ox oy wx wy : ℝ) (hwx : 0 < wx) (hwy : 0 < wy)
    (hroot : ∀ x, 0 ≤ (pt x).1 - ox ∧ (pt x).1 - ox < wx ∧
      0 ≤ ((pt x).2 - s * (pt x).1) - oy ∧ ((pt x).2 - s * (pt x).1) - oy < wy) :
    Tree X (ℤ × ℤ) where
  σ := σ
  nonneg := hσ
  total := hσ1
  cell j x := dyadicCell s ox oy wx wy j (pt x)
  root x y := by
    have hz : ∀ x, dyadicCell s ox oy wx wy 0 (pt x) = (0, 0) := by
      intro x
      obtain ⟨h1, h2, h3, h4⟩ := hroot x
      unfold dyadicCell
      simp only [pow_zero, one_mul, Prod.mk.injEq]
      constructor
      · rw [Int.floor_eq_iff]; constructor
        · simp only [Int.cast_zero]; exact div_nonneg h1 hwx.le
        · simp only [Int.cast_zero, zero_add]; rw [div_lt_one hwx]; exact h2
      · rw [Int.floor_eq_iff]; constructor
        · simp only [Int.cast_zero]; exact div_nonneg h3 hwy.le
        · simp only [Int.cast_zero, zero_add]; rw [div_lt_one hwy]; exact h4
    rw [hz x, hz y]
  nest j x y h := dyadicCell_nest s ox oy wx wy j (pt x) (pt y) h
  sep x y hxy := by
    have hne := hpt.ne hxy

    have hcoord : (pt x).1 ≠ (pt y).1 ∨
        (pt x).2 - s * (pt x).1 ≠ (pt y).2 - s * (pt y).1 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      apply hne
      apply Prod.ext hcon.1
      have := hcon.2
      rw [hcon.1] at this
      linarith
    have key : ∀ (u v w o : ℝ), 0 < w → u ≠ v →
        ∃ j : ℕ, ⌊(2 : ℝ) ^ j * (u - o) / w⌋ ≠ ⌊(2 : ℝ) ^ j * (v - o) / w⌋ := by
      intro u v w o hw huv
      have hd : 0 < |u - v| := abs_pos.2 (sub_ne_zero.2 huv)
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (w / |u - v|) (by norm_num : (1 : ℝ) < 2)
      refine ⟨j, fun heq => ?_⟩
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor heq
      have h2 : (2 : ℝ) ^ j * (u - o) / w - (2 : ℝ) ^ j * (v - o) / w = (2 : ℝ) ^ j * (u - v) / w := by
        ring
      rw [h2, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j), abs_of_pos hw,
        div_lt_one hw] at h1
      rw [div_lt_iff₀ hd] at hj
      linarith
    rcases hcoord with h | h
    · obtain ⟨j, hj⟩ := key _ _ wx ox hwx h
      exact ⟨j, fun heq => hj (by
        have := congrArg Prod.fst heq
        simpa [dyadicCell] using this)⟩
    · obtain ⟨j, hj⟩ := key _ _ wy oy hwy h
      exact ⟨j, fun heq => hj (by
        have := congrArg Prod.snd heq
        simpa [dyadicCell] using this)⟩
  four j x := by
    have hsub : (univ.filter (fun y => dyadicCell s ox oy wx wy j (pt y)
          = dyadicCell s ox oy wx wy j (pt x))).image (fun y => dyadicCell s ox oy wx wy (j + 1) (pt y))
        ⊆ (({0, 1} : Finset ℤ).image (fun e => 2 * (dyadicCell s ox oy wx wy j (pt x)).1 + e)) ×ˢ
          (({0, 1} : Finset ℤ).image (fun e => 2 * (dyadicCell s ox oy wx wy j (pt x)).2 + e)) := by
      intro b hb
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      simp only [mem_filter, mem_univ, true_and] at hy
      exact dyadicCell_children s ox oy wx wy j (pt x) (pt y) hy
    calc _ ≤ _ := card_le_card hsub
      _ = _ := card_product _ _
      _ ≤ 2 * 2 := Nat.mul_le_mul (le_trans card_image_le (by simp))
          (le_trans card_image_le (by simp))
      _ = 4 := rfl

end Rectangles
end Halving
