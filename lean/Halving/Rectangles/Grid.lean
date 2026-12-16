module

public import Halving.Rectangles.Prob

/-!
# §6.1: the spatial grid of a selected segment

On a selected segment the conditional distribution `σ_e` of the point is split along a nested
dyadic rectangle tree `Q_j` (every cell has at most four children).  A path stops at the first
cell of mass at most `2^{-D}` (a leaf), or at a cell with a single point (an indivisible heavy
atom).  Cells of mass `> 2^{-D}` are heavy; a tip is a heavy cell with a single point or with no
heavy child.  Each heavy cell chooses a tip below it, inside a heavy child when it is not a tip
itself, and each tip chooses a center point in a child carrying at least a quarter of its mass.

Results (`Tree X C` is the abstract nested partition; `dyadicTree` realises it by the shifted
dyadic grid in the sheared coordinates `(x, y - s_J x)`):

* `exists_stops`: every path stops (the point set is finite);
* `leaf_eq_of_mem`, `leaf_disjoint`: leaves are disjoint;
* `card_leaves_le`: at most `2^{CD}` distinct leaves of information at most `CD` (ordinary leaves);
* `card_image_desc_le`: the `b₀` extra layers give at most `4^{b₀}` small rectangles;
* `card_centers_lt`: fewer than `2^D` distinct centers (the tips are disjoint and heavy);
* `center_mem_parent`, `center_not_mem_leaf`: for a leaf of information `> CD`, the selected
  center of its parent lies in another child of the parent;
* `card_leaves_per_center_le`: for a fixed center and parent depth there are at most four
  such leaves;
* `categories_le`: the number of records of a selected segment is at most `2^{CD + 2(b₀+1)}`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Halving
namespace Rectangles

open Finset

/-- A nested hierarchy of partitions of a finite set of points with a probability `σ`:
`cell j x` is the depth-`j` cell of `x`; the root is one cell, cells are nested, distinct points
are eventually separated, and every cell has at most four children. -/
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

/-- The depth-`j` cell of `x` as a set of points. -/
def node (j : ℕ) (x : X) : Finset X := univ.filter (fun y => T.cell j y = T.cell j x)

/-- Its mass. -/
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

/-- From some depth on, every cell is a single point. -/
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

/-! ### Leaves -/

/-- The path of `x` stops at depth `j`: the cell has mass at most `2^{-D}` or a single point. -/
def Stops (D : ℝ) (j : ℕ) (x : X) : Prop :=
  T.mass j x ≤ (2 : ℝ) ^ (-D) ∨ (T.node j x).card ≤ 1

/-- **Every path stops**, since the point set is finite. -/
theorem exists_stops (D : ℝ) (x : X) : ∃ j, T.Stops D j x := by
  obtain ⟨J, hJ⟩ := T.exists_level_singleton
  exact ⟨J, Or.inr (by rw [hJ J le_rfl x, card_singleton])⟩

open Classical in
/-- Depth of the leaf (or indivisible heavy atom) of `x`. -/
noncomputable def leafLevel (D : ℝ) (x : X) : ℕ := Nat.find (T.exists_stops D x)

/-- The leaf of `x`. -/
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

/-- **Leaves are disjoint.** -/
theorem leaf_disjoint {D : ℝ} {x y : X} (h : T.leaf D x ≠ T.leaf D y) :
    Disjoint (T.leaf D x) (T.leaf D y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact h ((leaf_eq_of_mem hzx).symm.trans (leaf_eq_of_mem hzy))

variable (T)

/-- Disjoint sets each of mass at least `θ`: their number times `θ` is at most one. -/
theorem card_mul_le_of_disjoint (F : Finset X) (Q : X → Finset X)
    (hdisj : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Disjoint (Q x) (Q y)) (θ : ℝ)
    (hθ : ∀ x ∈ F, θ ≤ ∑ z ∈ Q x, T.σ z) : (F.card : ℝ) * θ ≤ 1 := by
  calc (F.card : ℝ) * θ = ∑ x ∈ F, θ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ F, ∑ z ∈ Q x, T.σ z := sum_le_sum hθ
    _ = ∑ z ∈ F.biUnion Q, T.σ z := by
        rw [sum_biUnion]
        intro x hx y hy hxy
        exact hdisj x hx y hy hxy
    _ ≤ ∑ z, T.σ z := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => T.nonneg z)
    _ = 1 := T.total

/-- **Ordinary leaves.**  Distinct leaves of mass at least `2^{-CD}` (information at most
`CD`) number at most `2^{CD}`. -/
theorem card_leaves_le (D CD : ℝ) (F : Finset X) (hinj : Set.InjOn (T.leaf D) F)
    (hm : ∀ x ∈ F, (2 : ℝ) ^ (-CD) ≤ ∑ z ∈ T.leaf D x, T.σ z) :
    (F.card : ℝ) ≤ (2 : ℝ) ^ CD := by
  have h := T.card_mul_le_of_disjoint F (T.leaf D)
    (fun x hx y hy hxy => leaf_disjoint (fun h => hxy (hinj hx hy h))) _ hm
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-CD) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_neg (by norm_num)] at h h2
  have h3 : (0 : ℝ) < (2 : ℝ) ^ CD := Real.rpow_pos_of_pos (by norm_num) _
  rwa [← div_eq_mul_inv, div_le_one h3] at h

/-! ### Children and descendants -/

/-- The children of a cell carry its mass. -/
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

/-- Some child carries at least a quarter of the mass. -/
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

/-- **Extra layers.**  A cell has at most `4^b` descendants `b` levels down. -/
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

/-! ### Heavy cells, tips and centers -/

/-- A heavy cell: mass `> 2^{-D}`. -/
def Heavy (D : ℝ) (j : ℕ) (x : X) : Prop := (2 : ℝ) ^ (-D) < T.mass j x

/-- A tip (terminal heavy node): a heavy cell that is a single point (indivisible heavy atom) or
has no heavy child, at any depth of the stopped tree, not only the deepest level. -/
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

/-- Below every heavy cell there is a tip; if the cell is not a tip, the tip lies in a heavy
child. -/
theorem exists_tip_below (D : ℝ) (j : ℕ) (x : X) (hH : T.Heavy D j x) :
    ∃ k y, j ≤ k ∧ y ∈ T.node j x ∧ T.IsTip D k y ∧
      (¬ T.IsTip D j x → ∃ c ∈ T.node j x, T.Heavy D (j + 1) c ∧ y ∈ T.node (j + 1) c) := by
  obtain ⟨J, hJ⟩ := T.exists_level_singleton
  suffices H : ∀ m j x, J - j ≤ m → T.Heavy D j x → ∃ k y, j ≤ k ∧ y ∈ T.node j x ∧
      T.IsTip D k y ∧
      (¬ T.IsTip D j x → ∃ c ∈ T.node j x, T.Heavy D (j + 1) c ∧ y ∈ T.node (j + 1) c) from
    H _ j x le_rfl hH
  intro m
  induction m with
  | zero =>
    intro j x hjm hH
    have hcard : (T.node j x).card ≤ 1 := by rw [hJ j (by omega) x, card_singleton]
    exact ⟨j, x, le_rfl, self_mem_node j x, ⟨hH, Or.inl hcard⟩,
      fun h => absurd ⟨hH, Or.inl hcard⟩ h⟩
  | succ m ih =>
    intro j x hjm hH
    by_cases htip : T.IsTip D j x
    · exact ⟨j, x, le_rfl, self_mem_node j x, htip, fun h => absurd htip h⟩
    · have h1 : ¬ ((T.node j x).card ≤ 1 ∨ ∀ y ∈ T.node j x, ¬ T.Heavy D (j + 1) y) :=
        fun h => htip ⟨hH, h⟩
      rw [not_or] at h1
      obtain ⟨hcard, hex⟩ := h1
      simp only [not_forall, not_not, exists_prop] at hex
      obtain ⟨y, hy, hyH⟩ := hex
      have hjJ : j < J := by
        by_contra hle
        rw [not_lt] at hle
        exact hcard (by rw [hJ j hle x, card_singleton])
      obtain ⟨k, y', hk, hy', htip', _⟩ := ih (j + 1) y (by omega) hyH
      refine ⟨k, y', by omega, ?_, htip', fun _ => ⟨y, hy, hyH, hy'⟩⟩
      have := node_mono (T := T) (Nat.le_succ j) y hy'
      rwa [node_eq_of_mem hy] at this

/-- Specification of the tip chosen below the depth-`j` cell `a`. -/
def TipSpec (D : ℝ) (j : ℕ) (a : C) (p : ℕ × X) : Prop :=
  T.cell j p.2 = a ∧ j ≤ p.1 ∧ T.IsTip D p.1 p.2 ∧
    ∀ x, T.cell j x = a → ¬ T.IsTip D j x →
      ∃ c, T.cell j c = a ∧ T.Heavy D (j + 1) c ∧ T.cell (j + 1) p.2 = T.cell (j + 1) c

theorem exists_tipSpec (D : ℝ) (j : ℕ) (x : X) (hH : T.Heavy D j x) :
    ∃ p, T.TipSpec D j (T.cell j x) p := by
  obtain ⟨k, y, hk, hy, htip, hc⟩ := T.exists_tip_below D j x hH
  refine ⟨(k, y), mem_node.1 hy, hk, htip, ?_⟩
  intro x' hx' hnt
  have hnt' : ¬ T.IsTip D j x := fun h => hnt ((isTip_congr hx').2 h)
  obtain ⟨c, hc1, hc2, hc3⟩ := hc hnt'
  exact ⟨c, mem_node.1 hc1, hc2, mem_node.1 hc3⟩

/-- Specification of the center chosen in the depth-`k` cell `a`: a point of it whose child
carries at least a quarter of the cell's mass. -/
def CtrSpec (k : ℕ) (a : C) (p : X) : Prop :=
  T.cell k p = a ∧ massOf T.σ (T.cell k) a ≤ 4 * T.mass (k + 1) p

theorem exists_ctrSpec (k : ℕ) (y : X) : ∃ p, T.CtrSpec k (T.cell k y) p := by
  obtain ⟨p, hp, hq⟩ := T.exists_quarter k y
  exact ⟨p, mem_node.1 hp, hq⟩

/-- **Tips are equal or disjoint.**  A tip (terminal heavy node) is any heavy node of the stopped
tree with no heavy child, or an indivisible heavy atom, at whatever depth; two tips are the same
point set or disjoint. -/
theorem tips_eq_or_disjoint (D : ℝ) (k k' : ℕ) (y y' : X) (ht : T.IsTip D k y)
    (ht' : T.IsTip D k' y') (hkk : k ≤ k') :
    T.node k y = T.node k' y' ∨ Disjoint (T.node k y) (T.node k' y') := by
  by_cases hd : Disjoint (T.node k y) (T.node k' y')
  · exact Or.inr hd
  left
  rw [Finset.not_disjoint_iff] at hd
  obtain ⟨z, hz, hz'⟩ := hd
  have e1 : T.cell k' z = T.cell k' y' := mem_node.1 hz'
  have e2 : T.cell k y' = T.cell k y := (cell_le hkk e1).symm.trans (mem_node.1 hz)
  have hy' : y' ∈ T.node k y := mem_node.2 e2
  rcases Nat.lt_or_ge k k' with hlt | hge
  · rcases ht.2 with hcard | hchild
    · have hsing : T.node k y = {y} := by
        apply eq_singleton_iff_unique_mem.2
        exact ⟨self_mem_node k y, fun w hw =>
          card_le_one.1 hcard w hw y (self_mem_node k y)⟩
      have hyy : y' = y := by rw [hsing] at hy'; exact mem_singleton.1 hy'
      rw [hsing]
      symm
      apply eq_singleton_iff_unique_mem.2
      refine ⟨by rw [← hyy]; exact self_mem_node k' y', fun w hw => ?_⟩
      have h2 := node_mono (T := T) (le_of_lt hlt) y' hw
      rw [node_eq_of_mem hy', hsing] at h2
      exact mem_singleton.1 h2
    · exfalso
      have h1 := hchild y' hy'
      unfold Heavy at h1
      rw [not_lt] at h1
      have h2 := mass_anti (T := T) (show k + 1 ≤ k' by omega) y'
      have h3 := ht'.1
      unfold Heavy at h3
      linarith
  · have hk : k = k' := le_antisymm hkk hge
    subst hk
    exact node_congr e2.symm

/-- **Fewer than `2^D` tips**: distinct tips are disjoint and each has mass `> 2^{-D}`. -/
theorem card_tipNodes_lt (D : ℝ) (F : Finset (Finset X))
    (hF : ∀ s ∈ F, ∃ k y, T.IsTip D k y ∧ T.node k y = s) :
    (F.card : ℝ) < (2 : ℝ) ^ D := by
  rcases F.eq_empty_or_nonempty with hE | hne
  · rw [hE, card_empty, Nat.cast_zero]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hdisj : (F : Set (Finset X)).PairwiseDisjoint (fun s => s) := by
    intro s hs s' hs' hne'
    obtain ⟨k, y, ht, rfl⟩ := hF s hs
    obtain ⟨k', y', ht', rfl⟩ := hF s' hs'
    show Disjoint (T.node k y) (T.node k' y')
    rcases le_total k k' with hle | hle
    · rcases T.tips_eq_or_disjoint D k k' y y' ht ht' hle with h | h
      · exact absurd h hne'
      · exact h
    · rcases T.tips_eq_or_disjoint D k' k y' y ht' ht hle with h | h
      · exact absurd h.symm hne'
      · exact h.symm
  have hsum : ∑ s ∈ F, ∑ z ∈ s, T.σ z ≤ 1 :=
    calc ∑ s ∈ F, ∑ z ∈ s, T.σ z = ∑ z ∈ F.biUnion (fun s => s), T.σ z :=
          (sum_biUnion hdisj).symm
      _ ≤ ∑ z, T.σ z := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun z _ _ => T.nonneg z)
      _ = 1 := T.total
  have hlt : ∑ s ∈ F, (2 : ℝ) ^ (-D) < ∑ s ∈ F, ∑ z ∈ s, T.σ z := by
    refine sum_lt_sum_of_nonempty hne fun s hs => ?_
    obtain ⟨k, y, ht, rfl⟩ := hF s hs
    exact ht.1
  rw [sum_const, nsmul_eq_mul] at hlt
  have h2 : (0 : ℝ) < (2 : ℝ) ^ D := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_neg (by norm_num)] at hlt
  have : (F.card : ℝ) * ((2 : ℝ) ^ D)⁻¹ < 1 := lt_of_lt_of_le hlt hsum
  rwa [← div_eq_mul_inv, div_lt_one h2] at this


variable [Nonempty X]

open Classical in
/-- The chosen center of the depth-`k` cell `a`. -/
noncomputable def ctrOf (k : ℕ) (a : C) : X :=
  if h : ∃ p, T.CtrSpec k a p then h.choose else Classical.arbitrary X

open Classical in
/-- The tip chosen below the depth-`j` cell `a`. -/
noncomputable def tipOf (D : ℝ) (j : ℕ) (a : C) : ℕ × X :=
  if h : ∃ p, T.TipSpec D j a p then h.choose else (j, Classical.arbitrary X)

/-- **The selected center** of the depth-`j` cell `a`: the center of its chosen tip. -/
noncomputable def cen (D : ℝ) (j : ℕ) (a : C) : X :=
  T.ctrOf (T.tipOf D j a).1 (T.cell (T.tipOf D j a).1 (T.tipOf D j a).2)

theorem ctrOf_spec (k : ℕ) (y : X) : T.CtrSpec k (T.cell k y) (T.ctrOf k (T.cell k y)) := by
  have h := T.exists_ctrSpec k y
  unfold ctrOf; rw [dite_eq_left h]; exact h.choose_spec

theorem tipOf_spec (D : ℝ) (j : ℕ) (x : X) (hH : T.Heavy D j x) :
    T.TipSpec D j (T.cell j x) (T.tipOf D j (T.cell j x)) := by
  have h := T.exists_tipSpec D j x hH
  unfold tipOf; rw [dite_eq_left h]; exact h.choose_spec

/-- The center of a heavy cell lies in the cell. -/
theorem center_mem_parent (D : ℝ) (j : ℕ) (x : X) (hH : T.Heavy D j x) :
    T.cen D j (T.cell j x) ∈ T.node j x := by
  obtain ⟨h1, h2, _, _⟩ := T.tipOf_spec D j x hH
  set p := T.tipOf D j (T.cell j x)
  obtain ⟨c1, _⟩ := T.ctrOf_spec p.1 p.2
  apply mem_node.2
  unfold cen
  rw [cell_le h2 c1, h1]

/-- The center of a heavy non-singleton cell lies in a child of mass `> 2^{-D}/4`. -/
theorem center_child_heavy (D : ℝ) (j : ℕ) (x : X) (hH : T.Heavy D j x)
    (hcard : 1 < (T.node j x).card) :
    (2 : ℝ) ^ (-D) / 4 < T.mass (j + 1) (T.cen D j (T.cell j x)) := by
  obtain ⟨h1, h2, htip, h4⟩ := T.tipOf_spec D j x hH
  set p := T.tipOf D j (T.cell j x) with hp
  obtain ⟨c1, c2⟩ := T.ctrOf_spec p.1 p.2
  have hcen : T.cen D j (T.cell j x) = T.ctrOf p.1 (T.cell p.1 p.2) := rfl
  by_cases hxt : T.IsTip D j x
  · -- the cell is a tip: the chosen tip is the cell itself
    have hchild : ∀ y ∈ T.node j x, ¬ T.Heavy D (j + 1) y := by
      rcases hxt.2 with h | h
      · exact absurd h (not_le.2 hcard)
      · exact h
    have hk : p.1 = j := by
      by_contra hne
      have hlt : j + 1 ≤ p.1 := by omega
      have hy : p.2 ∈ T.node j x := mem_node.2 h1
      have := hchild p.2 hy
      unfold Heavy at this
      rw [not_lt] at this
      have := mass_anti (T := T) hlt p.2
      have := htip.1
      unfold Heavy at this
      linarith
    rw [hcen]
    rw [hk] at c2 ⊢
    have hm : massOf T.σ (T.cell j) (T.cell j p.2) = T.mass j x := by
      rw [← mass_eq_massOf, mass_congr h1]
    rw [hm] at c2
    unfold Heavy at hH
    linarith
  · obtain ⟨c, hc1, hc2, hc3⟩ := h4 x rfl hxt
    have hk : j + 1 ≤ p.1 := by
      by_contra hle
      have hk' : p.1 = j := by omega
      have : T.IsTip D j p.2 := hk' ▸ htip
      exact hxt ((isTip_congr h1).1 this)
    rw [hcen]
    have : T.cell (j + 1) (T.ctrOf p.1 (T.cell p.1 p.2)) = T.cell (j + 1) c :=
      (cell_le hk c1).trans hc3
    rw [mass_congr this]
    unfold Heavy at hc2
    have : (0 : ℝ) < (2 : ℝ) ^ (-D) := Real.rpow_pos_of_pos (by norm_num) _
    linarith

/-- **The center of the parent of a leaf of information `> CD` is not in the leaf.**
If the leaf of `x` is at depth `j+1` with mass `< 2^{-CD} ≤ 2^{-D}/4`, its parent is heavy and
not a single point, and the parent's center lies in another child. -/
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
/-- **At most four leaves per center and parent depth.** -/
theorem card_leaves_per_center_le (D : ℝ) (j : ℕ) (c : X) :
    ((univ.filter (fun x => T.Heavy D j x ∧ T.cen D j (T.cell j x) = c)).image
      (T.cell (j + 1))).card ≤ 4 := by
  refine le_trans (card_le_card (image_subset_image ?_)) (T.four j c)
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx
  have := T.center_mem_parent D j x hx.1
  rw [hx.2] at this
  exact mem_node.2 (mem_node.1 this).symm

/-- Tips of distinct centers are disjoint. -/
theorem tips_disjoint (D : ℝ) (k k' : ℕ) (y y' : X) (ht : T.IsTip D k y) (ht' : T.IsTip D k' y')
    (hne : T.ctrOf k (T.cell k y) ≠ T.ctrOf k' (T.cell k' y')) (hkk : k ≤ k') :
    Disjoint (T.node k y) (T.node k' y') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have e1 : T.cell k' z = T.cell k' y' := mem_node.1 hz'
  have e2 : T.cell k y' = T.cell k y := (cell_le hkk e1).symm.trans (mem_node.1 hz)
  rcases Nat.lt_or_ge k k' with hlt | hge
  · -- the deeper tip lies in the shallower one
    have hy' : y' ∈ T.node k y := mem_node.2 e2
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

/-- **Fewer than `2^D` centers.** -/
theorem card_centers_lt (D : ℝ) (F : Finset X)
    (hF : ∀ c ∈ F, ∃ j x, T.Heavy D j x ∧ T.cen D j (T.cell j x) = c) :
    (F.card : ℝ) < (2 : ℝ) ^ D := by
  rcases F.eq_empty_or_nonempty with hE | hne
  · rw [hE, card_empty, Nat.cast_zero]; exact Real.rpow_pos_of_pos (by norm_num) _
  choose! jj xx hH hc using hF
  set tp : X → ℕ × X := fun c => T.tipOf D (jj c) (T.cell (jj c) (xx c))
  have hspec : ∀ c ∈ F, T.TipSpec D (jj c) (T.cell (jj c) (xx c)) (tp c) := fun c hc' =>
    T.tipOf_spec D (jj c) (xx c) (hH c hc')
  have hceq : ∀ c ∈ F, T.ctrOf (tp c).1 (T.cell (tp c).1 (tp c).2) = c := fun c hc' => hc c hc'
  have hdisj : ∀ c ∈ F, ∀ c' ∈ F, c ≠ c' →
      Disjoint (T.node (tp c).1 (tp c).2) (T.node (tp c').1 (tp c').2) := by
    intro c hcF c' hc'F hne'
    have ht := (hspec c hcF).2.2.1
    have ht' := (hspec c' hc'F).2.2.1
    have hne2 : T.ctrOf (tp c).1 (T.cell (tp c).1 (tp c).2)
        ≠ T.ctrOf (tp c').1 (T.cell (tp c').1 (tp c').2) := by
      rw [hceq c hcF, hceq c' hc'F]; exact hne'
    rcases le_total (tp c).1 (tp c').1 with hle | hle
    · exact T.tips_disjoint D _ _ _ _ ht ht' hne2 hle
    · exact (T.tips_disjoint D _ _ _ _ ht' ht (Ne.symm hne2) hle).symm
  have hsum : ∑ c ∈ F, ∑ z ∈ T.node (tp c).1 (tp c).2, T.σ z ≤ 1 := by
    rw [← sum_biUnion (fun c hc' c' hc'' h => hdisj c hc' c' hc'' h)]
    calc _ ≤ ∑ z, T.σ z := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun z _ _ => T.nonneg z)
      _ = 1 := T.total
  have hlt : ∑ c ∈ F, (2 : ℝ) ^ (-D) < ∑ c ∈ F, ∑ z ∈ T.node (tp c).1 (tp c).2, T.σ z :=
    sum_lt_sum_of_nonempty hne fun c hcF => (hspec c hcF).2.2.1.1
  rw [sum_const, nsmul_eq_mul] at hlt
  have h2 : (0 : ℝ) < (2 : ℝ) ^ D := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_neg (by norm_num)] at hlt
  have : (F.card : ℝ) * ((2 : ℝ) ^ D)⁻¹ < 1 := lt_of_lt_of_le hlt hsum
  rwa [← div_eq_mul_inv, div_lt_one h2] at this

end Tree

/-- **Number of records of a selected segment.**  The selection bit, at most `2^{CD}` ordinary
leaves with `4^{b₀}` small rectangles each, at most `2^D` centers with a binary flag, and the
heavy-atom category: at most `2^{CD + 2(b₀+1)}` records when `C ≥ 1`, `D ≥ 0`, `b₀ ≥ 1`. -/
theorem categories_le (C D : ℝ) (b0 : ℕ) (hC : 1 ≤ C) (hD : 0 ≤ D) (hb0 : 1 ≤ b0) :
    1 + (2 : ℝ) ^ (C * D) * 4 ^ b0 + 2 * (2 : ℝ) ^ D + 1
      ≤ (2 : ℝ) ^ (C * D + 2 * ((b0 : ℝ) + 1)) := by
  have hCD : (2 : ℝ) ^ D ≤ (2 : ℝ) ^ (C * D) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (C * D) := Real.one_le_rpow (by norm_num) (by nlinarith)
  have h4 : (4 : ℝ) ≤ 3 * 4 ^ b0 := by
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

/-! ### The shifted dyadic grid -/

/-- The depth-`j` cell of a point in the shifted anisotropic dyadic grid, in the sheared
coordinates `(x, y - s x)`, with root offsets `ox, oy` and root widths `wx, wy`. -/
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

/-- The shifted dyadic grid on a finite family of distinct points whose sheared coordinates lie
in the root rectangle `[ox, ox + wx) × [oy, oy + wy)` is a `Tree`. -/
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
    -- some sheared coordinate differs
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
