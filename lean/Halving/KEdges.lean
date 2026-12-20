module

public import Halving.KSets

@[expose] public section

namespace Halving

open Finset KSets

def IsKEdge (S : Finset Pt) (k : ℕ) (p q : Pt) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
    ((S.filter fun r => 0 < orient p q r).card = k ∨
      (S.filter fun r => orient p q r < 0).card = k)

open Classical in
noncomputable def kEdges (S : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  (S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsKEdge S k p q

private theorem transposition_height_eq {n : ℕ} {C : Sweep (Fin n)} {a : ℕ}
    {i j u v : Fin n} (hij : Transposition C a i j) (huv : Transposition C a u v)
    (hs : sl C i j = sl C u v) : C.val i (sl C i j) = C.val u (sl C i j) := by
  classical
  have hcard := huv.2.2
  rw [← hs] at hcard
  let H := (univ : Finset (Fin n)).filter fun r => C.val i (sl C i j) < C.val r (sl C i j)
  let U := (univ : Finset (Fin n)).filter fun r => C.val u (sl C i j) < C.val r (sl C i j)
  have heq : H.card = U.card := hij.2.2.trans hcard.symm
  rcases lt_trichotomy (C.val i (sl C i j)) (C.val u (sl C i j)) with hlt | h | hgt
  · have hsub : U ⊆ H := by
      intro r hr
      exact mem_filter.mpr ⟨mem_univ _, hlt.trans (mem_filter.mp hr).2⟩
    have he : U = H := eq_of_subset_of_card_le hsub heq.le
    have hu : u ∈ H := mem_filter.mpr ⟨mem_univ _, hlt⟩
    rw [← he] at hu
    exact False.elim (lt_irrefl _ (mem_filter.mp hu).2)
  · exact h
  · have hsub : H ⊆ U := by
      intro r hr
      exact mem_filter.mpr ⟨mem_univ _, hgt.trans (mem_filter.mp hr).2⟩
    have he : H = U := eq_of_subset_of_card_le hsub heq.ge
    have hi : i ∈ U := mem_filter.mpr ⟨mem_univ _, hgt⟩
    rw [← he] at hi
    exact False.elim (lt_irrefl _ (mem_filter.mp hi).2)

private theorem transposition_pair_eq {n : ℕ} {C : Sweep (Fin n)} {a : ℕ}
    {i j u v : Fin n} (hij : Transposition C a i j) (huv : Transposition C a u v)
    (hijlt : i < j) (huvlt : u < v) (hs : sl C i j = sl C u v) :
    (i, j) = (u, v) := by
  have he := transposition_height_eq hij huv hs
  have hv : C.val v (sl C i j) = C.val i (sl C i j) := by
    rw [hs, val_sl C huv.1, ← hs, ← he]
  have huij : u = i ∨ u = j := by
    by_contra! hn
    exact hij.2.1 u hn.1 hn.2 he.symm
  have hvij : v = i ∨ v = j := by
    by_contra! hn
    exact hij.2.1 v hn.1 hn.2 hv
  rcases huij with hu | hu <;> rcases hvij with hv' | hv' <;> subst u <;> subst v <;>
    first | rfl | omega

open Classical in
private noncomputable def transpositionPairs {n : ℕ} (C : Sweep (Fin n)) (a : ℕ) :
    Finset (Fin n × Fin n) :=
  univ.filter fun ij => ij.1 < ij.2 ∧ Transposition C a ij.1 ij.2

private theorem card_transpositionPairs_le {n : ℕ} (C : Sweep (Fin n)) (a : ℕ) :
    (transpositionPairs C a).card ≤ (transpositionSlopes C a).card := by
  classical
  have hcard : ((transpositionPairs C a).image (fun ij => sl C ij.1 ij.2)).card =
      (transpositionPairs C a).card := by
    apply card_image_of_injOn
    rintro ⟨i,j⟩ hij ⟨u,v⟩ huv hs
    obtain ⟨hlt, ht⟩ := (mem_filter.mp hij).2
    obtain ⟨hlt', ht'⟩ := (mem_filter.mp huv).2
    exact transposition_pair_eq ht ht' hlt hlt' hs
  rw [← hcard]
  apply card_le_card
  intro s hs
  obtain ⟨ij, hij, rfl⟩ := mem_image.mp hs
  exact mem_transpositionSlopes.mpr ⟨ij.1, ij.2, (mem_filter.mp hij).2.2, rfl⟩

private theorem transposition_of_side_count {n : ℕ} {C : Sweep (Fin n)}
    (hC : NoTriple C) {k : ℕ} {i j : Fin n} (hij : i ≠ j)
    (hk : (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)).card = k ∨
       (univ.filter fun r => C.val r (sl C i j) < C.val i (sl C i j)).card = k) :
    Transposition C k i j ∨ Transposition C (n - 2 - k) i j := by
  classical
  have hn : ∀ r, r ≠ i → r ≠ j → C.val r (sl C i j) ≠ C.val i (sl C i j) :=
    fun r hri hrj e => hC _ i j r hij hri.symm hrj.symm (val_sl C hij).symm e.symm
  rcases hk with hk | hk
  · exact Or.inl ⟨hij, hn, hk⟩
  · let U := (univ : Finset (Fin n)).filter fun r => C.val i (sl C i j) < C.val r (sl C i j)
    let L := (univ : Finset (Fin n)).filter fun r => C.val r (sl C i j) < C.val i (sl C i j)
    have hd : Disjoint U L := by
      rw [disjoint_left]
      intro r hu hl
      exact lt_asymm (mem_filter.mp hu).2 (mem_filter.mp hl).2
    have hu : U ∪ L = (univ.erase i).erase j := by
      ext r
      simp only [U, L, mem_union, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · intro hr
        have he : C.val r (sl C i j) ≠ C.val i (sl C i j) := by
          rcases hr with h | h
          · exact h.ne'
          · exact h.ne
        exact ⟨fun e => he (by rw [e]; exact val_sl C hij), fun e => he (by rw [e]), trivial⟩
      · rintro ⟨hrj, hri, -⟩
        rcases lt_or_gt_of_ne (hn r hri hrj) with h | h
        · exact Or.inr h
        · exact Or.inl h
    have hsum : U.card + L.card = n - 2 := by
      rw [← card_union_of_disjoint hd, hu, card_erase_of_mem (by simp [hij.symm]),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    exact Or.inr ⟨hij, hn, by change U.card = n - 2 - k; change L.card = k at hk; omega⟩

private theorem kEdges_card_le {S : Finset Pt} (hS : NoThreeCollinear S) (k : ℕ)
    {n : ℕ} {P : Fin n → Pt} (hPinj : Function.Injective P) (hSP : S = univ.map ⟨P, hPinj⟩)
    {t : ℝ} {C : Sweep (Fin n)}
    (hx : ∀ r, C.x r = (P r).1 + t * (P r).2) (hy : ∀ r, C.y r = (P r).2) :
    (kEdges S k).card ≤ (transpositionSlopes C k).card +
      (transpositionSlopes C (n - 2 - k)).card := by
  classical
  have hPS : ∀ r, P r ∈ S := by
    intro r
    rw [hSP]
    exact mem_map_of_mem _ (mem_univ r)
  have hsurj : ∀ p ∈ S, ∃ r, P r = p := by
    intro p hp
    rw [hSP] at hp
    obtain ⟨r, -, hr⟩ := mem_map.mp hp
    exact ⟨r, hr⟩
  have hC : NoTriple C := noTriple_of_shear hS hPinj hPS hx hy
  have htrans : ∀ i j, i ≠ j → IsKEdge S k (P i) (P j) →
      Transposition C k i j ∨ Transposition C (n - 2 - k) i j := by
    intro i j hij he
    have hfilter (f : Pt → Prop) [DecidablePred f] :
        (S.filter f).card = (univ.filter (fun r => f (P r))).card := by
      have hm : (S.filter f) = (univ.filter (fun r => f (P r))).map ⟨P, hPinj⟩ := by
        ext r
        simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hr, hf⟩
          obtain ⟨a, rfl⟩ := hsurj r hr
          exact ⟨a, hf, rfl⟩
        · rintro ⟨a, hf, rfl⟩
          exact ⟨hPS a, hf⟩
      rw [hm, card_map]
    have hcount := he.2.2.2
    rw [hfilter, hfilter] at hcount
    have hdx : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne hij.symm)
    have hori := orient_val C P t hx hy hij
    apply transposition_of_side_count hC hij
    rcases lt_or_gt_of_ne hdx with hneg | hpos
    · have e1 : (univ.filter fun r => 0 < orient (P i) (P j) (P r)) =
          univ.filter (fun r => C.val i (sl C i j) < C.val r (sl C i j)) := by
        apply filter_congr
        intro r _
        constructor
        · intro hr
          by_contra! hh
          have := mul_nonneg_of_nonpos_of_nonpos hneg.le (sub_nonpos.mpr hh)
          linarith [hori r]
        · intro hr
          have := mul_neg_of_neg_of_pos hneg (sub_pos.mpr hr)
          linarith [hori r]
      have e2 : (univ.filter fun r => orient (P i) (P j) (P r) < 0) =
          univ.filter (fun r => C.val r (sl C i j) < C.val i (sl C i j)) := by
        apply filter_congr
        intro r _
        constructor
        · intro hr
          by_contra! hh
          have := mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr hh)
          linarith [hori r]
        · intro hr
          have := mul_pos_of_neg_of_neg hneg (sub_neg.mpr hr)
          linarith [hori r]
      rwa [e1, e2] at hcount
    · have e1 : (univ.filter fun r => 0 < orient (P i) (P j) (P r)) =
          univ.filter (fun r => C.val r (sl C i j) < C.val i (sl C i j)) := by
        apply filter_congr
        intro r _
        constructor
        · intro hr
          by_contra! hh
          have := mul_nonneg hpos.le (sub_nonneg.mpr hh)
          linarith [hori r]
        · intro hr
          have := mul_neg_of_pos_of_neg hpos (sub_neg.mpr hr)
          linarith [hori r]
      have e2 : (univ.filter fun r => orient (P i) (P j) (P r) < 0) =
          univ.filter (fun r => C.val i (sl C i j) < C.val r (sl C i j)) := by
        apply filter_congr
        intro r _
        constructor
        · intro hr
          by_contra! hh
          have := mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hh)
          linarith [hori r]
        · intro hr
          have := mul_pos hpos (sub_pos.mpr hr)
          linarith [hori r]
      rw [e1, e2] at hcount
      exact hcount.symm
  let E := transpositionPairs C k ∪ transpositionPairs C (n - 2 - k)
  have hsub : kEdges S k ⊆ E.image (fun ij => {P ij.1, P ij.2}) := by
    intro T hT
    obtain ⟨p, q, rfl, he⟩ := (mem_filter.mp hT).2
    obtain ⟨i, rfl⟩ := hsurj p he.1
    obtain ⟨j, rfl⟩ := hsurj q he.2.1
    have hij : i ≠ j := fun e => he.2.2.1 (congrArg P e)
    have hmem (a b : Fin n) (hab : a < b) (h : IsKEdge S k (P a) (P b)) :
        (a,b) ∈ E := by
      rcases htrans a b hab.ne h with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hab, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hab, h⟩)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact mem_image.mpr ⟨(i,j), hmem i j hlt he, rfl⟩
    · have he' : IsKEdge S k (P j) (P i) := by
        refine ⟨he.2.1, he.1, he.2.2.1.symm, ?_⟩
        have hsymm : ∀ r, orient (P j) (P i) r = -orient (P i) (P j) r := by
          intro r
          unfold orient
          ring
        simpa only [hsymm, neg_pos, neg_lt_zero] using he.2.2.2.symm
      exact mem_image.mpr ⟨(j,i), hmem j i hlt he', by simp [Finset.pair_comm]⟩
  calc (kEdges S k).card ≤ (E.image (fun ij => {P ij.1, P ij.2})).card :=
        card_le_card hsub
    _ ≤ E.card := card_image_le
    _ ≤ (transpositionPairs C k).card + (transpositionPairs C (n - 2 - k)).card :=
      card_union_le _ _
    _ ≤ _ := add_le_add (card_transpositionPairs_le C _) (card_transpositionPairs_le C _)

theorem kEdges_upper_all (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S → ∀ k : ℕ, k + 2 ≤ S.card →
      ((kEdges S k).card : ℝ) ≤ C * S.card * ((k + 1 : ℕ) : ℝ) ^ ε := by
  obtain ⟨K, hK, hb⟩ := card_transpositionSlopes_le ε hε
  refine ⟨2 * K, by positivity, fun S hS k hk => ?_⟩
  obtain ⟨P, hPinj, t, C, hSP, -, hx, hy⟩ := exists_shear S ∅
  have hle := kEdges_card_le hS k hPinj hSP hx hy
  have h1 := hb C (a := k) (r := k + 1) (by omega) (Or.inl le_rfl)
  have h2 := hb C (a := S.card - 2 - k) (r := k + 1) (by omega) (Or.inr (by omega))
  have hle' : ((kEdges S k).card : ℝ) ≤
      (transpositionSlopes C k).card + (transpositionSlopes C (S.card - 2 - k)).card := by
    exact_mod_cast hle
  linarith

theorem Proof.kEdges_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S → ∀ k : ℕ, 2 * (k + 1) ≤ S.card →
      ((kEdges S k).card : ℝ) ≤ C * S.card * ((k + 1 : ℕ) : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := kEdges_upper_all ε hε
  exact ⟨C, hC, fun S hS k hk => h S hS k (by omega)⟩

end Halving
