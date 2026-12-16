module

public import Halving.Defs
public import Halving.Sweep

/-!
# From halving lines to the activity function

A generic shear `(x, y) ↦ (x + t y, y)` preserves orientations and makes all `x`-coordinates
distinct.  Distinct halving lines have distinct slopes; around each such slope a small generic
interval contains a change of the rank-`n/2` marked set.  Hence `n` points with `X ≥ 1` halving
lines give `X` disjoint intervals of activity at least one point, i.e. `1/n ≤ A X`.
-/

@[expose] public section

namespace Halving

open Finset

/-! ### Slopes and values of a sweep -/

/-- The slope at which the values of `i` and `j` coincide. -/
private noncomputable def sl {ι : Type*} (C : Sweep ι) (i j : ι) : ℝ :=
  (C.y j - C.y i) / (C.x j - C.x i)

private lemma val_sl {ι : Type*} (C : Sweep ι) {i j : ι} (hij : i ≠ j) :
    C.val j (sl C i j) = C.val i (sl C i j) := by
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hij))
  have h1 : sl C i j * (C.x j - C.x i) = C.y j - C.y i := div_mul_cancel₀ _ hd
  simp only [Sweep.val]
  linear_combination h1

private lemma generic_of_ne_sl {ι : Type*} (C : Sweep ι) {s : ℝ}
    (hs : ∀ i j, s ≠ sl C i j) : C.Generic s := by
  intro a b hab
  by_contra hne
  have hd : C.x b - C.x a ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hne))
  apply hs a b
  simp only [Sweep.val] at hab
  unfold sl
  rw [eq_div_iff hd]
  linear_combination -hab

/-- A finite set of reals is uniformly separated. -/
private lemma exists_sep (F : Finset ℝ) :
    ∃ ε > 0, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ε ≤ |a - b| := by
  classical
  let D : Finset ℝ :=
    ((F ×ˢ F).filter (fun p : ℝ × ℝ => p.1 ≠ p.2)).image (fun p => |p.1 - p.2|)
  by_cases hne : D.Nonempty
  · refine ⟨D.min' hne, ?_, ?_⟩
    · obtain ⟨p, hp, hpe⟩ := mem_image.mp (D.min'_mem hne)
      rw [← hpe]
      exact abs_pos.mpr (sub_ne_zero.mpr (mem_filter.mp hp).2)
    · intro a ha b hb hab
      exact D.min'_le _ (mem_image.mpr ⟨(a, b), by simp [ha, hb, hab], rfl⟩)
  · refine ⟨1, one_pos, ?_⟩
    intro a ha b hb hab
    exact absurd ⟨_, mem_image.mpr ⟨(a, b), by simp [ha, hb, hab], rfl⟩⟩ hne

/-- An affine function of the slope keeps its sign on a window around `s0` that avoids its zero. -/
private lemma sign_keep {a b s0 s ε : ℝ} (hs : |s - s0| < ε) (h0 : s0 * a - b ≠ 0)
    (hsep : b / a ≠ s0 → ε ≤ |b / a - s0|) : (0 < s * a - b ↔ 0 < s0 * a - b) := by
  by_cases ha : a = 0
  · subst ha; simp
  have hz : b / a ≠ s0 := by
    intro h; apply h0; rw [← h, div_mul_cancel₀ b ha, sub_self]
  obtain ⟨z, hbz, hsep'⟩ : ∃ z, b = z * a ∧ ε ≤ |z - s0| :=
    ⟨b / a, (div_mul_cancel₀ b ha).symm, hsep hz⟩
  subst hbz
  have key : 0 < (s - z) * (s0 - z) := by
    rcases abs_lt.mp hs with ⟨h1, h2⟩
    rcases le_or_gt 0 (z - s0) with h | h
    · rw [abs_of_nonneg h] at hsep'
      have e1 : s - z < 0 := by linarith
      have e2 : s0 - z < 0 := by linarith
      exact mul_pos_of_neg_of_neg e1 e2
    · rw [abs_of_neg h] at hsep'
      have e1 : 0 < s - z := by linarith
      have e2 : 0 < s0 - z := by linarith
      exact mul_pos e1 e2
  have hprod : 0 < (s * a - z * a) * (s0 * a - z * a) := by
    have e : (s * a - z * a) * (s0 * a - z * a) = a ^ 2 * ((s - z) * (s0 - z)) := by ring
    rw [e]
    exact mul_pos (sq_pos_of_ne_zero ha) key
  constructor
  · intro h; by_contra h'; rw [not_lt] at h'; nlinarith
  · intro h; by_contra h'; rw [not_lt] at h'; nlinarith

/-! ### Halving pairs in value space -/

/-- `i, j` is a halving pair of the sweep: at the slope where their values tie, no other point
ties with them and `m` points lie strictly above and `m` strictly below, `2 m + 2 = n`. -/
private def HV {ι : Type*} [Fintype ι] (C : Sweep ι) (i j : ι) : Prop :=
  i ≠ j ∧ (∀ r, r ≠ i → r ≠ j → C.val r (sl C i j) ≠ C.val i (sl C i j)) ∧
    ∃ m : ℕ, 2 * m + 2 = Fintype.card ι ∧
      (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)).card = m ∧
      (univ.filter fun r => C.val r (sl C i j) < C.val i (sl C i j)).card = m

private lemma HV_not_lt {ι : Type*} [Fintype ι] (C : Sweep ι) {i j i' j' : ι}
    (h : HV C i j) (h' : HV C i' j') (hs : sl C i j = sl C i' j') :
    ¬ C.val i (sl C i j) < C.val i' (sl C i j) := by
  intro hlt
  obtain ⟨-, -, m, hm, hU, -⟩ := h
  obtain ⟨-, -, m', hm', -, hL'⟩ := h'
  rw [← hs] at hL'
  have hsub : (univ.filter fun r => ¬ C.val r (sl C i j) < C.val i' (sl C i j)) ⊆
      (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)) := by
    intro r
    simp only [mem_filter, mem_univ, true_and, not_lt]
    intro hr
    linarith
  have hc := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun r => C.val r (sl C i j) < C.val i' (sl C i j))
  have hle := card_le_card hsub
  rw [hL', card_univ] at hc
  omega

private lemma HV_unique {ι : Type*} [Fintype ι] (C : Sweep ι) {i j i' j' : ι}
    (h : HV C i j) (h' : HV C i' j') (hs : sl C i j = sl C i' j') :
    (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := by
  have h1 := HV_not_lt C h h' hs
  have h2 := HV_not_lt C h' h hs.symm
  rw [← hs] at h2
  have heq : C.val i' (sl C i j) = C.val i (sl C i j) := by
    rw [not_lt] at h1 h2; linarith
  have hj' : C.val j' (sl C i j) = C.val i (sl C i j) := by
    rw [hs, val_sl C h'.1, ← hs, heq]
  have hne := h'.1
  obtain ⟨-, hno, -⟩ := h
  have hi' : i' = i ∨ i' = j := by
    by_contra hc; rw [not_or] at hc; exact hno i' hc.1 hc.2 heq
  have hj'' : j' = i ∨ j' = j := by
    by_contra hc; rw [not_or] at hc; exact hno j' hc.1 hc.2 hj'
  rcases hi' with rfl | rfl <;> rcases hj'' with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne

/-- Near the tie slope of a halving pair `i, j`, the point `i` is marked exactly when `j` is
not above it. -/
private lemma marked_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Sweep ι) {i j : ι}
    (h : HV C i j) {ε : ℝ} (hsep : ∀ r, sl C i r ≠ sl C i j → ε ≤ |sl C i r - sl C i j|)
    {s : ℝ} (hs : |s - sl C i j| < ε) :
    i ∈ C.marked (Fintype.card ι / 2) s ↔ ¬ C.val i s < C.val j s := by
  obtain ⟨hij, hno, m, hm, hU, -⟩ := h
  have hj0 : ¬ C.val i (sl C i j) < C.val j (sl C i j) := by
    rw [val_sl C hij]; exact lt_irrefl _
  have keep : ∀ r, r ≠ j → (C.val i s < C.val r s ↔ C.val i (sl C i j) < C.val r (sl C i j)) := by
    intro r hrj
    by_cases hri : r = i
    · subst hri; simp
    have hk := sign_keep (a := C.x r - C.x i) (b := C.y r - C.y i) hs ?_ (fun hne => hsep r hne)
    · have e : ∀ u, C.val r u - C.val i u = u * (C.x r - C.x i) - (C.y r - C.y i) := by
        intro u; simp only [Sweep.val]; ring
      have e1 := e s
      have e2 := e (sl C i j)
      constructor
      · intro hh; have := hk.mp (by linarith); linarith
      · intro hh; have := hk.mpr (by linarith); linarith
    · intro h0
      apply hno r hri hrj
      simp only [Sweep.val]
      linear_combination h0
  have hcard : (univ.filter fun r => C.val i s < C.val r s).card =
      if C.val i s < C.val j s then m + 1 else m := by
    split_ifs with hj
    · have e : (univ.filter fun r => C.val i s < C.val r s) =
          insert j (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)) := by
        ext r
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        by_cases hrj : r = j
        · subst hrj; simp [hj]
        · rw [keep r hrj]; simp [hrj]
      rw [e, card_insert_of_notMem, hU]
      simp [hj0]
    · have e : (univ.filter fun r => C.val i s < C.val r s) =
          (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)) := by
        ext r
        simp only [mem_filter, mem_univ, true_and]
        by_cases hrj : r = j
        · subst hrj; simp [hj, hj0]
        · exact keep r hrj
      rw [e, hU]
  have hmk : i ∈ C.marked (Fintype.card ι / 2) s ↔
      (univ.filter fun r => C.val i s < C.val r s).card < Fintype.card ι / 2 := by
    unfold Sweep.marked
    simp only [mem_filter, mem_univ, true_and]
  rw [hmk, hcard, ← hm]
  by_cases hj : C.val i s < C.val j s
  · simp only [hj, ↓reduceIte, not_true_eq_false, iff_false]; omega
  · simp only [hj, ↓reduceIte, not_false_eq_true, iff_true]; omega

/-- The first point of a halving pair is active on a small window around the tie slope. -/
private lemma active_of_HV {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Sweep ι) {i j : ι}
    (h : HV C i j) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r, sl C i r ≠ sl C i j → 2 * δ ≤ |sl C i r - sl C i j|)
    (hgen : ∀ s, |s - sl C i j| = δ → C.Generic s) :
    C.Active (Fintype.card ι / 2) (sl C i j - δ) (sl C i j + δ) i := by
  have hlo : |sl C i j - δ - sl C i j| = δ := by
    rw [show sl C i j - δ - sl C i j = -δ by ring, abs_neg, abs_of_pos hδ]
  have hhi : |sl C i j + δ - sl C i j| = δ := by
    rw [show sl C i j + δ - sl C i j = δ by ring, abs_of_pos hδ]
  have m1 := marked_iff C h hsep (s := sl C i j - δ) (by rw [hlo]; linarith)
  have m2 := marked_iff C h hsep (s := sl C i j + δ) (by rw [hhi]; linarith)
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm h.1))
  have hv : ∀ s, C.val j s - C.val i s = (s - sl C i j) * (C.x j - C.x i) := by
    intro s
    have := val_sl C h.1
    simp only [Sweep.val] at this ⊢
    linear_combination this
  have g1 := hgen _ hlo
  have g2 := hgen _ hhi
  have v1 := hv (sl C i j - δ)
  have v2 := hv (sl C i j + δ)
  rw [show sl C i j - δ - sl C i j = -δ by ring] at v1
  rw [show sl C i j + δ - sl C i j = δ by ring] at v2
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have p1 := mul_neg_of_pos_of_neg hδ hneg
    refine ⟨sl C i j + δ, sl C i j - δ, by linarith, le_refl _, le_refl _, by linarith,
      g2, g1, ?_, ?_⟩
    · rw [m2]; intro hlt; linarith
    · rw [m1, not_not]; linarith
  · have p1 := mul_pos hδ hpos
    refine ⟨sl C i j - δ, sl C i j + δ, le_refl _, by linarith, by linarith, le_refl _,
      g1, g2, ?_, ?_⟩
    · rw [m1]; intro hlt; linarith
    · rw [m2, not_not]; linarith

/-! ### From the point set to the sweep -/

/-- After the shear `(X, Y) ↦ (X + t Y, Y)`, the value gap at the tie slope of `i, j` is the
orientation of `P i, P j, P r` up to the factor `-(x j - x i)`. -/
private lemma orient_val {ι : Type*} (C : Sweep ι) (P : ι → Pt) (t : ℝ)
    (hx : ∀ r, C.x r = (P r).1 + t * (P r).2) (hy : ∀ r, C.y r = (P r).2)
    {i j : ι} (hij : i ≠ j) (r : ι) :
    (C.x j - C.x i) * (C.val r (sl C i j) - C.val i (sl C i j)) = -orient (P i) (P j) (P r) := by
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hij))
  have h1 : sl C i j * (C.x j - C.x i) = C.y j - C.y i := div_mul_cancel₀ _ hd
  simp only [Sweep.val, orient, hx, hy] at h1 ⊢
  linear_combination ((P r).1 + t * (P r).2 - ((P i).1 + t * (P i).2)) * h1

private lemma HV_of_isHalving {n : ℕ} (C : Sweep (Fin n)) (P : Fin n → Pt) (t : ℝ)
    (hx : ∀ r, C.x r = (P r).1 + t * (P r).2) (hy : ∀ r, C.y r = (P r).2)
    (hPinj : Function.Injective P) {S : Finset Pt} (hSP : S = univ.map ⟨P, hPinj⟩)
    (hS : NoThreeCollinear S) {i j : Fin n} (h : IsHalving S (P i) (P j)) : HV C i j := by
  obtain ⟨-, -, hne, hpos, hneg⟩ := h
  have hij : i ≠ j := fun e => hne (congrArg P e)
  have hcard : S.card = n := by rw [hSP, card_map, card_univ, Fintype.card_fin]
  have hPS : ∀ r, P r ∈ S := by
    intro r; rw [hSP]; exact mem_map_of_mem _ (mem_univ r)
  have tpos : (S.filter fun r => 0 < orient (P i) (P j) r).card =
      (univ.filter fun r => 0 < orient (P i) (P j) (P r)).card := by
    rw [hSP, filter_map, card_map]; rfl
  have tneg : (S.filter fun r => orient (P i) (P j) r < 0).card =
      (univ.filter fun r => orient (P i) (P j) (P r) < 0).card := by
    rw [hSP, filter_map, card_map]; rfl
  rw [tpos, hcard] at hpos
  rw [tneg, hcard] at hneg
  have hid := orient_val C P t hx hy hij
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hij))
  refine ⟨hij, ?_, (univ.filter fun r => 0 < orient (P i) (P j) (P r)).card, by
    rw [Fintype.card_fin]; exact hpos, ?_⟩
  · intro r hri hrj heq
    have := hid r
    rw [heq, sub_self, mul_zero] at this
    exact hS (P i) (hPS i) (P j) (hPS j) (P r) (hPS r) hne (fun e => hri (hPinj e).symm)
      (fun e => hrj (hPinj e).symm) (by linarith)
  · rcases lt_or_gt_of_ne hd with hdn | hdp
    · have e1 : (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)) =
          univ.filter fun r => 0 < orient (P i) (P j) (P r) := by
        apply filter_congr; intro r _
        have := hid r
        constructor
        · intro hh; nlinarith
        · intro hh; nlinarith
      have e2 : (univ.filter fun r => C.val r (sl C i j) < C.val i (sl C i j)) =
          univ.filter fun r => orient (P i) (P j) (P r) < 0 := by
        apply filter_congr; intro r _
        have := hid r
        constructor
        · intro hh; nlinarith
        · intro hh; nlinarith
      rw [e1, e2]; omega
    · have e1 : (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)) =
          univ.filter fun r => orient (P i) (P j) (P r) < 0 := by
        apply filter_congr; intro r _
        have := hid r
        constructor
        · intro hh; nlinarith
        · intro hh; nlinarith
      have e2 : (univ.filter fun r => C.val r (sl C i j) < C.val i (sl C i j)) =
          univ.filter fun r => 0 < orient (P i) (P j) (P r) := by
        apply filter_congr; intro r _
        have := hid r
        constructor
        · intro hh; nlinarith
        · intro hh; nlinarith
      rw [e1, e2]; omega

/-- `1 / |S| ∈ AValues X` where `X` is the number of halving lines (when `X ≠ 0`). -/
theorem inv_card_mem_AValues {S : Finset Pt} (hS : NoThreeCollinear S)
    (hX : (halvingLines S).card ≠ 0) :
    (1 : ℝ) / S.card ∈ AValues (halvingLines S).card := by
  classical
  -- enumerate `S`
  let P : Fin S.card → Pt := fun r => (S.equivFin.symm r : Pt)
  have hPinj : Function.Injective P := Subtype.val_injective.comp S.equivFin.symm.injective
  have hsurj : ∀ p ∈ S, ∃ r, P r = p := fun p hp => ⟨S.equivFin ⟨p, hp⟩, by simp [P]⟩
  have hSP : S = univ.map ⟨P, hPinj⟩ := by
    ext p
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · intro hp; exact hsurj p hp
    · rintro ⟨r, rfl⟩; exact (S.equivFin.symm r).2
  -- a shear making the `x`-coordinates distinct
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((univ : Finset (Fin S.card × Fin S.card)).image
      fun ij => -((P ij.1).1 - (P ij.2).1) / ((P ij.1).2 - (P ij.2).2))
  have hxinj : Function.Injective fun r : Fin S.card => (P r).1 + t * (P r).2 := by
    intro a b hab
    simp only at hab
    by_contra hne
    by_cases h2 : (P a).2 = (P b).2
    · apply hne; apply hPinj
      refine Prod.ext ?_ h2
      rw [h2] at hab; linarith
    · apply ht
      refine mem_image.mpr ⟨(a, b), mem_univ _, ?_⟩
      have hd : (P a).2 - (P b).2 ≠ 0 := sub_ne_zero.mpr h2
      simp only
      rw [div_eq_iff hd]
      linear_combination -hab
  let C : Sweep (Fin S.card) := ⟨fun r => (P r).1 + t * (P r).2, fun r => (P r).2, hxinj⟩
  have hHV : ∀ i j, IsHalving S (P i) (P j) → HV C i j := fun i j h =>
    HV_of_isHalving C P t (fun _ => rfl) (fun _ => rfl) hPinj hSP hS h
  -- critical slopes and their separation
  let F : Finset ℝ := (univ : Finset (Fin S.card × Fin S.card)).image fun ij => sl C ij.1 ij.2
  have hslF : ∀ a b, sl C a b ∈ F := fun a b => mem_image.mpr ⟨(a, b), mem_univ _, rfl⟩
  obtain ⟨ε, hε, hF⟩ := exists_sep F
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hgen : ∀ s0 ∈ F, ∀ s, |s - s0| = δ → C.Generic s := by
    intro s0 hs0 s hs
    apply generic_of_ne_sl
    intro a b hab
    have hne : sl C a b ≠ s0 := by
      intro e; rw [hab, e, sub_self, abs_zero] at hs; linarith
    have := hF _ (hslF a b) _ hs0 hne
    rw [← hab, hs] at this
    linarith
  -- halving slopes
  let H : Finset ℝ := ((univ : Finset (Fin S.card × Fin S.card)).filter
    fun ij => HV C ij.1 ij.2).image fun ij => sl C ij.1 ij.2
  have hHF : ∀ s ∈ H, ∃ i j, HV C i j ∧ sl C i j = s := by
    intro s hs
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hs
    exact ⟨i, j, (mem_filter.mp hij).2, rfl⟩
  have hHsubF : ∀ s ∈ H, s ∈ F := by
    intro s hs; obtain ⟨i, j, -, rfl⟩ := hHF s hs; exact hslF i j
  have hle : (halvingLines S).card ≤ H.card := by
    apply card_le_card_of_surjOn (fun s => if h : ∃ ij : Fin S.card × Fin S.card,
      HV C ij.1 ij.2 ∧ sl C ij.1 ij.2 = s then ({P h.choose.1, P h.choose.2} : Finset Pt) else ∅)
    intro T hT
    rw [mem_coe] at hT
    unfold halvingLines at hT
    obtain ⟨-, p, q, rfl, hpq⟩ := mem_filter.mp hT
    obtain ⟨i, rfl⟩ := hsurj p hpq.1
    obtain ⟨j, rfl⟩ := hsurj q hpq.2.1
    have hv := hHV i j hpq
    refine ⟨sl C i j, mem_coe.mpr (mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩),
      ?_⟩
    have hex : ∃ ij : Fin S.card × Fin S.card, HV C ij.1 ij.2 ∧ sl C ij.1 ij.2 = sl C i j :=
      ⟨(i, j), hv, rfl⟩
    show (if h : ∃ ij : Fin S.card × Fin S.card,
      HV C ij.1 ij.2 ∧ sl C ij.1 ij.2 = sl C i j then ({P h.choose.1, P h.choose.2} : Finset Pt)
        else ∅) = {P i, P j}
    rw [dite_eq_left hex]
    obtain ⟨hv', hs'⟩ := hex.choose_spec
    rcases HV_unique C hv hv' hs'.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, pair_comm]
  -- the intervals
  let σ : Fin (halvingLines S).card → ℝ := fun a => H.orderEmbOfFin rfl (Fin.castLE hle a)
  have hσH : ∀ a, σ a ∈ H := fun a => H.orderEmbOfFin_mem rfl _
  have hσmono : StrictMono σ := fun a b hab =>
    (H.orderEmbOfFin rfl).strictMono (by exact hab)
  have habs : ∀ a, |σ a - δ - σ a| = δ ∧ |σ a + δ - σ a| = δ := by
    intro a
    refine ⟨?_, ?_⟩
    · rw [show σ a - δ - σ a = -δ by ring, abs_neg, abs_of_pos hδ]
    · rw [show σ a + δ - σ a = δ by ring, abs_of_pos hδ]
  let I : Intervals C (halvingLines S).card :=
    { u := fun a => σ a - δ
      v := fun a => σ a + δ
      gen_u := fun a => hgen _ (hHsubF _ (hσH a)) _ (habs a).1
      gen_v := fun a => hgen _ (hHsubF _ (hσH a)) _ (habs a).2
      lt := fun a => by linarith
      disj := fun a b hab => by
        have h1 := hσmono hab
        have h2 := hF _ (hHsubF _ (hσH a)) _ (hHsubF _ (hσH b)) (ne_of_lt h1)
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h1)] at h2
        linarith }
  -- `S` is nonempty
  have hNpos : 0 < S.card := by
    obtain ⟨T, hT⟩ := card_pos.mp (Nat.pos_of_ne_zero hX)
    unfold halvingLines at hT
    obtain ⟨-, p, q, -, hpq⟩ := mem_filter.mp hT
    have := hpq.2.2.2.1
    omega
  rw [AValues, Set.mem_ofPred_eq]
  refine ⟨by positivity, S.card, C, S.card / 2, I, hNpos, ?_⟩
  intro a
  obtain ⟨i, j, hv, hs⟩ := hHF _ (hσH a)
  have hact : C.Active (S.card / 2) (I.u a) (I.v a) i := by
    show C.Active (S.card / 2) (σ a - δ) (σ a + δ) i
    rw [← hs]
    have := active_of_HV C hv hδ
      (fun r hr => by have := hF _ (hslF i r) _ (hslF i j) hr; linarith)
      (fun s hs' => hgen _ (hslF i j) s hs')
    rwa [Fintype.card_fin] at this
  have hpos : 1 ≤ C.activity (S.card / 2) (I.u a) (I.v a) :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hact⟩⟩
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  rw [one_div_mul_cancel hn]
  exact_mod_cast hpos

end Halving
