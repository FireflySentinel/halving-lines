module

public import Halving.Defs
public import Halving.KSetsSweep

/-!
# `k`-edges and `k`-sets

A *`k`-edge* of a finite planar set `S` is a line through two points of `S` one of whose open
sides contains exactly `k` points of `S`; a *`k`-set* is a `k`-element subset of `S` that a
line strictly separates from the rest of `S`.  For even `|S|` the halving lines are the
`(|S|/2 - 1)`-edges (`halvingLines_eq_kEdges`).

After a generic shear, a `k`-edge is a swap pair of the sweep with `k` or `|S| - 2 - k` points
above (`kEdges_card_le`), and a `k`-set is a rank-`k` marked set or the complement of a
rank-`(|S| - k)` marked set at a generic slope (`kSets_card_le`).
-/

@[expose] public section

namespace Halving

open Finset

/-- The line through `p` and `q` is a `k`-edge of `S`: one of its open sides contains exactly
`k` points of `S`. -/
def IsKEdge (S : Finset Pt) (k : ℕ) (p q : Pt) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
    ((S.filter fun r => 0 < orient p q r).card = k ∨ (S.filter fun r => orient p q r < 0).card = k)

open Classical in
/-- The `k`-edges of `S`, each recorded as the two-point subset of `S` it passes through. -/
noncomputable def kEdges (S : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  (S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsKEdge S k p q

/-- `T` is a `k`-set of `S`: a `k`-element subset of `S` that a line strictly separates from the
rest of `S`. -/
def IsKSet (S : Finset Pt) (k : ℕ) (T : Finset Pt) : Prop :=
  T ⊆ S ∧ T.card = k ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    (∀ p ∈ T, a * p.1 + b * p.2 < c) ∧ ∀ p ∈ S, p ∉ T → c < a * p.1 + b * p.2

open Classical in
/-- The `k`-sets of `S`. -/
noncomputable def kSets (S : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  (S.powersetCard k).filter fun T => IsKSet S k T

/-- With no three points collinear, the two open sides of a line through two points of `S`
contain `|S| - 2` points together. -/
theorem card_sides {S : Finset Pt} (hS : NoThreeCollinear S) {p q : Pt} (hp : p ∈ S)
    (hq : q ∈ S) (hpq : p ≠ q) :
    (S.filter fun r => 0 < orient p q r).card + (S.filter fun r => orient p q r < 0).card + 2 =
      S.card := by
  classical
  have h0 : ∀ r ∈ S, r ≠ p → r ≠ q → orient p q r ≠ 0 :=
    fun r hr hrp hrq => hS p hp q hq r hr hpq (Ne.symm hrp) (Ne.symm hrq)
  have hp0 : orient p q p = 0 := by unfold orient; ring
  have hq0 : orient p q q = 0 := by unfold orient; ring
  have e : S.filter (fun r => ¬ 0 < orient p q r) =
      insert p (insert q (S.filter fun r => orient p q r < 0)) := by
    ext r
    simp only [mem_filter, mem_insert, not_lt]
    constructor
    · rintro ⟨hr, hle⟩
      by_cases hrp : r = p
      · exact Or.inl hrp
      by_cases hrq : r = q
      · exact Or.inr (Or.inl hrq)
      exact Or.inr (Or.inr ⟨hr, lt_of_le_of_ne hle (h0 r hr hrp hrq)⟩)
    · rintro (hr | hr | ⟨hr, hlt⟩)
      · rw [hr]; exact ⟨hp, hp0.le⟩
      · rw [hr]; exact ⟨hq, hq0.le⟩
      · exact ⟨hr, hlt.le⟩
  have hq' : q ∉ S.filter fun r => orient p q r < 0 := by simp [hq0]
  have hp' : p ∉ insert q (S.filter fun r => orient p q r < 0) := by simp [hp0, hpq]
  have hc := card_filter_add_card_filter_not (s := S) (fun r => 0 < orient p q r)
  rw [e, card_insert_of_notMem hp', card_insert_of_notMem hq'] at hc
  omega

theorem isHalving_iff_isKEdge {S : Finset Pt} (hS : NoThreeCollinear S) (he : Even S.card)
    {p q : Pt} : IsHalving S p q ↔ IsKEdge S (S.card / 2 - 1) p q := by
  constructor
  · rintro ⟨hp, hq, hpq, h1, -⟩
    exact ⟨hp, hq, hpq, Or.inl (by omega)⟩
  · rintro ⟨hp, hq, hpq, h⟩
    have hsum := card_sides hS hp hq hpq
    obtain ⟨m, hm⟩ := he
    refine ⟨hp, hq, hpq, ?_, ?_⟩ <;> rcases h with h | h <;> omega

/-- For even `|S|`, the halving lines are the `(|S|/2 - 1)`-edges. -/
theorem halvingLines_eq_kEdges {S : Finset Pt} (hS : NoThreeCollinear S) (he : Even S.card) :
    halvingLines S = kEdges S (S.card / 2 - 1) := by
  unfold halvingLines kEdges
  ext T
  simp only [mem_filter]
  constructor
  · rintro ⟨hT, p, q, rfl, h⟩
    exact ⟨hT, p, q, rfl, (isHalving_iff_isKEdge hS he).mp h⟩
  · rintro ⟨hT, p, q, rfl, h⟩
    exact ⟨hT, p, q, rfl, (isHalving_iff_isKEdge hS he).mpr h⟩

namespace KSets

/-! ### The sheared sweep -/

/-- An enumeration `P` of `S` and a shear `(X, Y) ↦ (X + t Y, Y)` with `t ∉ B` making the
`x`-coordinates distinct. -/
theorem exists_shear (S : Finset Pt) (B : Finset ℝ) :
    ∃ (P : Fin S.card → Pt) (hPinj : Function.Injective P) (t : ℝ) (C : Sweep (Fin S.card)),
      S = univ.map ⟨P, hPinj⟩ ∧ t ∉ B ∧ (∀ r, C.x r = (P r).1 + t * (P r).2) ∧
        ∀ r, C.y r = (P r).2 := by
  classical
  let P : Fin S.card → Pt := fun r => (S.equivFin.symm r : Pt)
  have hPinj : Function.Injective P := Subtype.val_injective.comp S.equivFin.symm.injective
  have hsurj : ∀ p ∈ S, ∃ r, P r = p := fun p hp => ⟨S.equivFin ⟨p, hp⟩, by simp [P]⟩
  have hSP : S = univ.map ⟨P, hPinj⟩ := by
    ext p
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · intro hp; exact hsurj p hp
    · rintro ⟨r, rfl⟩; exact (S.equivFin.symm r).2
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    (B ∪ (univ : Finset (Fin S.card × Fin S.card)).image
      fun ij => -((P ij.1).1 - (P ij.2).1) / ((P ij.1).2 - (P ij.2).2))
  have htB : t ∉ B := fun h => ht (mem_union_left _ h)
  have hxinj : Function.Injective fun r : Fin S.card => (P r).1 + t * (P r).2 := by
    intro a b hab
    simp only at hab
    by_contra hne
    by_cases h2 : (P a).2 = (P b).2
    · apply hne; apply hPinj
      refine Prod.ext ?_ h2
      rw [h2] at hab; linarith
    · apply ht
      refine mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, ?_⟩)
      have hd : (P a).2 - (P b).2 ≠ 0 := sub_ne_zero.mpr h2
      simp only
      rw [div_eq_iff hd]
      linear_combination -hab
  exact ⟨P, hPinj, t, ⟨fun r => (P r).1 + t * (P r).2, fun r => (P r).2, hxinj⟩, hSP, htB,
    fun _ => rfl, fun _ => rfl⟩

/-- After the shear, the value gap at the tie slope of `i, j` is the orientation of
`P i, P j, P r` up to the factor `-(x j - x i)`. -/
theorem orient_val {ι : Type*} (C : Sweep ι) (P : ι → Pt) (t : ℝ)
    (hx : ∀ r, C.x r = (P r).1 + t * (P r).2) (hy : ∀ r, C.y r = (P r).2)
    {i j : ι} (hij : i ≠ j) (r : ι) :
    (C.x j - C.x i) * (C.val r (sl C i j) - C.val i (sl C i j)) =
      -orient (P i) (P j) (P r) := by
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hij))
  have h1 : sl C i j * (C.x j - C.x i) = C.y j - C.y i := div_mul_cancel₀ _ hd
  simp only [Sweep.val, orient, hx, hy] at h1 ⊢
  linear_combination ((P r).1 + t * (P r).2 - ((P i).1 + t * (P i).2)) * h1

theorem noTriple_of_shear {S : Finset Pt} (hS : NoThreeCollinear S) {n : ℕ} {P : Fin n → Pt}
    (hPinj : Function.Injective P) (hPS : ∀ r, P r ∈ S) {t : ℝ} {C : Sweep (Fin n)}
    (hx : ∀ r, C.x r = (P r).1 + t * (P r).2) (hy : ∀ r, C.y r = (P r).2) : NoTriple C := by
  intro s i j r hij hir hjr e1 e2
  have hs := sl_eq_of_val_eq C hij e1
  have := orient_val C P t hx hy hij r
  rw [hs, ← e2, sub_self, mul_zero] at this
  exact hS _ (hPS i) _ (hPS j) _ (hPS r) (fun e => hij (hPinj e)) (fun e => hir (hPinj e))
    (fun e => hjr (hPinj e)) (by linarith)

/-! ### `k`-edges -/

/-- Every pair `i ≠ j` is a swap pair, with as many points above as one of the open sides of the
line `P i P j` contains. -/
theorem swapPair_of_ne {S : Finset Pt} (hS : NoThreeCollinear S) {n : ℕ} {P : Fin n → Pt}
    (hPinj : Function.Injective P) (hSP : S = univ.map ⟨P, hPinj⟩) {t : ℝ} {C : Sweep (Fin n)}
    (hx : ∀ r, C.x r = (P r).1 + t * (P r).2) (hy : ∀ r, C.y r = (P r).2)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ a, SwapPair C a i j ∧ (a = (S.filter fun r => 0 < orient (P i) (P j) r).card ∨
      a = (S.filter fun r => orient (P i) (P j) r < 0).card) := by
  have hPS : ∀ r, P r ∈ S := by
    intro r; rw [hSP]; exact mem_map_of_mem _ (mem_univ r)
  have hne : P i ≠ P j := fun e => hij (hPinj e)
  have tpos : (S.filter fun r => 0 < orient (P i) (P j) r).card =
      (univ.filter fun r => 0 < orient (P i) (P j) (P r)).card := by
    rw [hSP, filter_map, card_map]; rfl
  have tneg : (S.filter fun r => orient (P i) (P j) r < 0).card =
      (univ.filter fun r => orient (P i) (P j) (P r) < 0).card := by
    rw [hSP, filter_map, card_map]; rfl
  have hid := orient_val C P t hx hy hij
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hij))
  refine ⟨_, ⟨hij, ?_, rfl⟩, ?_⟩
  · intro r hri hrj heq
    have := hid r
    rw [heq, sub_self, mul_zero] at this
    exact hS (P i) (hPS i) (P j) (hPS j) (P r) (hPS r) hne (fun e => hri (hPinj e).symm)
      (fun e => hrj (hPinj e).symm) (by linarith)
  · rw [tpos, tneg]
    rcases lt_or_gt_of_ne hd with hdn | hdp
    · left
      congr 1
      apply filter_congr
      intro r _
      have := hid r
      constructor
      · intro hh; nlinarith
      · intro hh; nlinarith
    · right
      congr 1
      apply filter_congr
      intro r _
      have := hid r
      constructor
      · intro hh; nlinarith
      · intro hh; nlinarith

/-- The `k`-edges are at most the tie slopes of swap pairs with `k` or `|S| - 2 - k` points
above. -/
theorem kEdges_card_le {S : Finset Pt} (hS : NoThreeCollinear S) (k : ℕ) {n : ℕ}
    {P : Fin n → Pt} (hPinj : Function.Injective P) (hSP : S = univ.map ⟨P, hPinj⟩) {t : ℝ}
    {C : Sweep (Fin n)} (hx : ∀ r, C.x r = (P r).1 + t * (P r).2) (hy : ∀ r, C.y r = (P r).2) :
    (kEdges S k).card ≤ (swapSlopes C k).card + (swapSlopes C (S.card - 2 - k)).card := by
  classical
  have hsurj : ∀ p ∈ S, ∃ r, P r = p := by
    intro p hp
    rw [hSP] at hp
    obtain ⟨r, -, hr⟩ := mem_map.mp hp
    exact ⟨r, hr⟩
  let g : ℕ → ℝ → Finset Pt := fun a σ =>
    if h : ∃ ij : Fin n × Fin n, SwapPair C a ij.1 ij.2 ∧ sl C ij.1 ij.2 = σ then
      {P h.choose.1, P h.choose.2} else ∅
  have hg : ∀ a i j, SwapPair C a i j → g a (sl C i j) = {P i, P j} := by
    intro a i j hv
    have hex : ∃ ij : Fin n × Fin n, SwapPair C a ij.1 ij.2 ∧ sl C ij.1 ij.2 = sl C i j :=
      ⟨(i, j), hv, rfl⟩
    show (if h : ∃ ij : Fin n × Fin n, SwapPair C a ij.1 ij.2 ∧ sl C ij.1 ij.2 = sl C i j then
      ({P h.choose.1, P h.choose.2} : Finset Pt) else ∅) = {P i, P j}
    rw [dite_eq_left hex]
    obtain ⟨hv', hs'⟩ := hex.choose_spec
    rcases hv.unique hv' hs'.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, pair_comm]
  have hsub : kEdges S k ⊆ (swapSlopes C k).image (g k) ∪
      (swapSlopes C (S.card - 2 - k)).image (g (S.card - 2 - k)) := by
    intro T hT
    unfold kEdges at hT
    obtain ⟨-, p, q, rfl, hpq⟩ := mem_filter.mp hT
    obtain ⟨hp, hq, hne, hk⟩ := hpq
    obtain ⟨i, rfl⟩ := hsurj p hp
    obtain ⟨j, rfl⟩ := hsurj q hq
    have hij : i ≠ j := fun e => hne (congrArg P e)
    obtain ⟨a, hv, ha⟩ := swapPair_of_ne hS hPinj hSP hx hy hij
    have hsum := card_sides hS hp hq hne
    have hak : a = k ∨ a = S.card - 2 - k := by
      rcases ha with ha | ha <;> rcases hk with hk | hk
      · left; omega
      · right; omega
      · right; omega
      · left; omega
    rcases hak with hak | hak
    · rw [hak] at hv
      exact mem_union_left _
        (mem_image.mpr ⟨sl C i j, mem_swapSlopes.mpr ⟨i, j, hv, rfl⟩, hg _ i j hv⟩)
    · rw [hak] at hv
      exact mem_union_right _
        (mem_image.mpr ⟨sl C i j, mem_swapSlopes.mpr ⟨i, j, hv, rfl⟩, hg _ i j hv⟩)
  calc (kEdges S k).card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := add_le_add card_image_le card_image_le

/-! ### `k`-sets -/

/-- If exactly the points of `U` have value above `θ` at `s` and `|U| = k`, then `U` is the
rank-`k` marked set at `s`. -/
theorem marked_eq_of_threshold {ι : Type*} [Fintype ι] (C : Sweep ι) {k : ℕ} {s θ : ℝ}
    {U : Finset ι} (hU : ∀ r, r ∈ U ↔ θ < C.val r s) (hk : U.card = k) :
    C.marked k s = U := by
  classical
  ext r
  rw [C.mem_marked]
  constructor
  · intro h
    by_contra hr
    rw [hU, not_lt] at hr
    apply absurd h
    rw [not_lt, ← hk]
    apply card_le_card
    intro j hj
    simp only [mem_filter, mem_univ, true_and]
    have := (hU j).mp hj
    linarith
  · intro hr
    have hrU := (hU r).mp hr
    have hsub : (univ.filter fun j => C.val r s < C.val j s) ⊆ U.erase r := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      refine mem_erase.mpr ⟨fun e => ?_, (hU j).mpr (lt_trans hrU hj)⟩
      rw [e] at hj
      exact lt_irrefl _ hj
    have h1 := card_le_card hsub
    rw [card_erase_of_mem hr, hk] at h1
    have h0 : 0 < U.card := card_pos.mpr ⟨r, hr⟩
    omega

/-- A generic slope near `s0` at which every point stays on the same side of the level `θ`. -/
theorem exists_generic_near {ι : Type*} [Fintype ι] (C : Sweep ι) (s0 θ : ℝ)
    (hθ : ∀ r, C.val r s0 ≠ θ) :
    ∃ s, C.Generic s ∧ ∀ r, (θ < C.val r s ↔ θ < C.val r s0) := by
  classical
  obtain ⟨ε, hε, hεle⟩ := exists_pos_le (fun r => |C.val r s0 - θ|)
    (fun r => abs_pos.mpr (sub_ne_zero.mpr (hθ r)))
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + ∑ r, |C.x r| := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ r, |C.x r| := sum_nonneg (fun r _ => abs_nonneg _)
  have hX0 : 0 < X := by rw [hX]; linarith
  have hxX : ∀ r, |C.x r| ≤ X := by
    intro r
    have := single_le_sum (f := fun r => |C.x r|) (fun r _ => abs_nonneg _) (mem_univ r)
    rw [hX]
    linarith
  have hρ : 0 < ε / X := div_pos hε hX0
  obtain ⟨s, hs, hsF⟩ :=
    (Set.Ioo_infinite (show s0 < s0 + ε / X by linarith)).exists_notMem_finset (tieSlopes C)
  have hgs : C.Generic s := by
    apply generic_of_forall_ne
    intro i j _ e
    apply hsF
    rw [← e]
    exact sl_mem_tieSlopes C i j
  refine ⟨s, hgs, fun r => ?_⟩
  have hs1 : s0 < s := hs.1
  have hs2 : s < s0 + ε / X := hs.2
  have hdiff : |C.val r s - C.val r s0| < ε := by
    have e : C.val r s - C.val r s0 = (s - s0) * C.x r := by simp only [Sweep.val]; ring
    rw [e, abs_mul, abs_of_pos (sub_pos.mpr hs1)]
    calc (s - s0) * |C.x r| ≤ (s - s0) * X := mul_le_mul_of_nonneg_left (hxX r) (by linarith)
      _ < ε / X * X := mul_lt_mul_of_pos_right (by linarith) hX0
      _ = ε := div_mul_cancel₀ ε hX0.ne'
  have hm := hεle r
  rcases abs_lt.mp hdiff with ⟨h1, h2⟩
  constructor
  · intro h
    by_contra h'
    rw [not_lt] at h'
    rw [abs_of_nonpos (by linarith)] at hm
    linarith
  · intro h
    by_contra h'
    rw [not_lt] at h'
    rw [abs_of_pos (by linarith)] at hm
    linarith

open Classical in
/-- For a `k`-set `T`, the shear parameter that would make its chosen separator vertical. -/
noncomputable def sepSlope (S : Finset Pt) (k : ℕ) (T : Finset Pt) : ℝ :=
  if h : IsKSet S k T then h.2.2.choose_spec.choose / h.2.2.choose else 0

theorem _root_.Halving.IsKSet.sep_spec {S T : Finset Pt} {k : ℕ} (h : IsKSet S k T) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (∀ p ∈ T, a * p.1 + b * p.2 < c) ∧
      (∀ p ∈ S, p ∉ T → c < a * p.1 + b * p.2) ∧ (a ≠ 0 → sepSlope S k T = b / a) := by
  have hspec := h.2.2.choose_spec.choose_spec.choose_spec
  refine ⟨h.2.2.choose, h.2.2.choose_spec.choose, h.2.2.choose_spec.choose_spec.choose,
    hspec.1, hspec.2.1, hspec.2.2, fun _ => ?_⟩
  unfold sepSlope
  rw [dite_eq_left h]

/-- A `k`-set has a separator that the shear with parameter `t ≠ sepSlope S k T` keeps
non-vertical. -/
theorem _root_.Halving.IsKSet.exists_sep {S T : Finset Pt} {k : ℕ} (h : IsKSet S k T) {t : ℝ}
    (ht : t ≠ sepSlope S k T) :
    ∃ a b c : ℝ, b - a * t ≠ 0 ∧ (∀ p ∈ T, a * p.1 + b * p.2 < c) ∧
      ∀ p ∈ S, p ∉ T → c < a * p.1 + b * p.2 := by
  obtain ⟨a, b, c, hab, h1, h2, hsl⟩ := h.sep_spec
  refine ⟨a, b, c, ?_, h1, h2⟩
  intro e
  by_cases ha : a = 0
  · rw [ha, zero_mul, sub_zero] at e
    exact hab.elim (fun h => h ha) (fun h => h e)
  · apply ht
    rw [hsl ha, eq_div_iff ha]
    linarith

/-- The `k`-sets are at most the rank-`k` marked sets plus the complements of the
rank-`(|S| - k)` marked sets at generic slopes; hence at most the tie slopes of swap pairs with
`k - 1` or `|S| - k - 1` points above, plus two. -/
theorem kSets_card_le {S : Finset Pt} (hS : NoThreeCollinear S) {k n : ℕ} {P : Fin n → Pt}
    (hPinj : Function.Injective P) (hSP : S = univ.map ⟨P, hPinj⟩) {t : ℝ} {C : Sweep (Fin n)}
    (hx : ∀ r, C.x r = (P r).1 + t * (P r).2) (hy : ∀ r, C.y r = (P r).2)
    (ht : ∀ T ∈ kSets S k, t ≠ sepSlope S k T) :
    (kSets S k).card ≤
      (swapSlopes C (k - 1)).card + 1 + ((swapSlopes C (S.card - k - 1)).card + 1) := by
  classical
  have hPS : ∀ r, P r ∈ S := by
    intro r; rw [hSP]; exact mem_map_of_mem _ (mem_univ r)
  have hsurj : ∀ p ∈ S, ∃ r, P r = p := by
    intro p hp
    rw [hSP] at hp
    obtain ⟨r, -, hr⟩ := mem_map.mp hp
    exact ⟨r, hr⟩
  have hC : NoTriple C := noTriple_of_shear hS hPinj hPS hx hy
  obtain ⟨M1, hM1, hM1s⟩ := exists_markedSets hC k
  obtain ⟨M2, hM2, hM2s⟩ := exists_markedSets hC (S.card - k)
  have hsub : kSets S k ⊆ M1.image (fun U => U.map ⟨P, hPinj⟩) ∪
      M2.image (fun U => S \ U.map ⟨P, hPinj⟩) := by
    intro T hT
    have hK : IsKSet S k T := (mem_filter.mp hT).2
    obtain ⟨a, b, c, hβ0, h1, h2⟩ := hK.exists_sep (ht T hT)
    obtain ⟨hTS, hTk, -⟩ := hK
    -- the separator in the sheared coordinates
    obtain ⟨β, hβ⟩ : ∃ β, β = b - a * t := ⟨_, rfl⟩
    rw [← hβ] at hβ0
    obtain ⟨s0, hs0⟩ : ∃ s0, s0 = -a / β := ⟨_, rfl⟩
    have hs0β : s0 * β = -a := by rw [hs0]; exact div_mul_cancel₀ _ hβ0
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = -c / β := ⟨_, rfl⟩
    have hθβ : θ * β = -c := by rw [hθ]; exact div_mul_cancel₀ _ hβ0
    have hval : ∀ r, a * (P r).1 + b * (P r).2 = -β * C.val r s0 := by
      intro r
      simp only [Sweep.val, hx, hy]
      linear_combination ((P r).1 + t * (P r).2) * hs0β - (P r).2 * hβ
    have hin : ∀ r, P r ∈ T → -β * C.val r s0 < c := by
      intro r hr; rw [← hval]; exact h1 _ hr
    have hout : ∀ r, P r ∉ T → c < -β * C.val r s0 := by
      intro r hr; rw [← hval]; exact h2 _ (hPS r) hr
    have hne : ∀ r, C.val r s0 ≠ θ := by
      intro r e
      by_cases hr : P r ∈ T
      · have := hin r hr; rw [e] at this; linarith
      · have := hout r hr; rw [e] at this; linarith
    obtain ⟨s, hs, hside⟩ := exists_generic_near C s0 θ hne
    rcases lt_or_gt_of_ne hβ0 with hneg | hpos
    · -- `T` lies above the separator: its complement is a marked set
      have hsideT : ∀ r, P r ∉ T ↔ θ < C.val r s0 := by
        intro r
        constructor
        · intro hr
          have := hout r hr
          have h' : (-β) * θ < (-β) * C.val r s0 := by linarith
          exact lt_of_mul_lt_mul_left h' (by linarith)
        · intro hr hr'
          have := hin r hr'
          have h' : (-β) * C.val r s0 < (-β) * θ := by linarith
          have := lt_of_mul_lt_mul_left h' (by linarith)
          linarith
      set U : Finset (Fin n) := univ.filter fun r => P r ∉ T with hUdef
      have hU : ∀ r, r ∈ U ↔ θ < C.val r s := by
        intro r
        rw [hUdef, mem_filter, hside r, ← hsideT r]
        simp
      have hmap : U.map ⟨P, hPinj⟩ = S \ T := by
        ext p
        simp only [hUdef, mem_map, mem_filter, mem_univ, true_and, mem_sdiff,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨r, hr, rfl⟩
          exact ⟨hPS r, hr⟩
        · rintro ⟨hp, hpT⟩
          obtain ⟨r, rfl⟩ := hsurj p hp
          exact ⟨r, hpT, rfl⟩
      have hUk : U.card = S.card - k := by
        rw [← hTk, ← card_sdiff_of_subset hTS, ← hmap, card_map]
      have hm : C.marked (S.card - k) s = U := marked_eq_of_threshold C hU hUk
      refine mem_union_right _ (mem_image.mpr ⟨U, ?_, ?_⟩)
      · rw [← hm]; exact hM2s s hs
      · rw [hmap, Finset.sdiff_sdiff_eq_self hTS]
    · -- `T` lies below the separator: it is a marked set
      have hsideT : ∀ r, P r ∈ T ↔ θ < C.val r s0 := by
        intro r
        constructor
        · intro hr
          have := hin r hr
          have h' : β * θ < β * C.val r s0 := by linarith
          exact lt_of_mul_lt_mul_left h' hpos.le
        · intro hr
          by_contra hr'
          have := hout r hr'
          have h' : β * C.val r s0 < β * θ := by linarith
          have := lt_of_mul_lt_mul_left h' hpos.le
          linarith
      set U : Finset (Fin n) := univ.filter fun r => P r ∈ T with hUdef
      have hU : ∀ r, r ∈ U ↔ θ < C.val r s := by
        intro r
        rw [hUdef, mem_filter, hside r, ← hsideT r]
        simp
      have hmap : U.map ⟨P, hPinj⟩ = T := by
        ext p
        simp only [hUdef, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨r, hr, rfl⟩
          exact hr
        · intro hp
          obtain ⟨r, rfl⟩ := hsurj p (hTS hp)
          exact ⟨r, hp, rfl⟩
      have hUk : U.card = k := by
        rw [← hTk, ← hmap, card_map]
      have hm : C.marked k s = U := marked_eq_of_threshold C hU hUk
      refine mem_union_left _ (mem_image.mpr ⟨U, ?_, hmap⟩)
      rw [← hm]; exact hM1s s hs
  calc (kSets S k).card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ M1.card + M2.card := add_le_add card_image_le card_image_le
    _ ≤ _ := add_le_add hM1 hM2

end KSets

end Halving
