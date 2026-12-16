module

public import Halving.Exponent

/-!
# Swaps at a fixed rank

For a sweep `C` the values of two points `i ≠ j` coincide at the slope `sl C i j`.  The pair is a
*swap pair with `a` points above* when at this slope no other point ties with `i` and exactly `a`
points have a strictly larger value than `i`.

* Distinct swap pairs with the same `a` have distinct tie slopes (`SwapPair.unique`).
* On a small generic window around the tie slope, `i` is active at rank `a + 1`
  (`SwapPair.active`); hence `N` points with `X` such tie slopes give `1 / N ∈ AValues X`
  (`inv_mem_AValues`).
* If no three values ever tie, the rank-`k` marked set is the same at two generic slopes between
  which there is no tie slope of a swap pair with `k - 1` points above (`marked_eq`).  Hence the
  rank-`k` marked sets at generic slopes are at most one more than these tie slopes
  (`exists_markedSets`).
-/

@[expose] public section

namespace Halving

namespace KSets

open Finset

variable {ι : Type*}

/-! ### Tie slopes -/

/-- The slope at which the values of `i` and `j` coincide. -/
noncomputable def sl (C : Sweep ι) (i j : ι) : ℝ :=
  (C.y j - C.y i) / (C.x j - C.x i)

theorem val_sub (C : Sweep ι) {i j : ι} (hij : i ≠ j) (s : ℝ) :
    C.val j s - C.val i s = (s - sl C i j) * (C.x j - C.x i) := by
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hij))
  have h1 : sl C i j * (C.x j - C.x i) = C.y j - C.y i := div_mul_cancel₀ _ hd
  simp only [Sweep.val]
  linear_combination h1

theorem val_sl (C : Sweep ι) {i j : ι} (hij : i ≠ j) :
    C.val j (sl C i j) = C.val i (sl C i j) := by
  have := val_sub C hij (sl C i j)
  rw [sub_self, zero_mul, sub_eq_zero] at this
  exact this

theorem sl_eq_of_val_eq (C : Sweep ι) {i j : ι} (hij : i ≠ j) {s : ℝ}
    (h : C.val i s = C.val j s) : sl C i j = s := by
  have e := val_sub C hij s
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hij))
  rw [h, sub_self] at e
  have := (mul_eq_zero.mp e.symm).resolve_right hd
  linarith

theorem generic_of_forall_ne (C : Sweep ι) {s : ℝ} (hs : ∀ i j, i ≠ j → sl C i j ≠ s) :
    C.Generic s := by
  intro i j hij
  by_contra hne
  exact hs i j hne (sl_eq_of_val_eq C hne hij)

theorem sl_ne_of_generic (C : Sweep ι) {s : ℝ} (hs : C.Generic s) {i j : ι} (hij : i ≠ j) :
    sl C i j ≠ s := by
  intro e
  apply hij
  apply hs
  have := val_sl C hij
  rw [e] at this
  exact this.symm

/-- Away from the tie slope of `i, r`, the order of their values is the same at `s` and `σ`. -/
theorem order_keep (C : Sweep ι) {i r : ι} (hir : i ≠ r) {σ s : ℝ}
    (h : 0 < (s - sl C i r) * (σ - sl C i r)) :
    (C.val i s < C.val r s ↔ C.val i σ < C.val r σ) := by
  have e1 := val_sub C hir s
  have e2 := val_sub C hir σ
  have hd : C.x r - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hir))
  have hsq : 0 < (C.x r - C.x i) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd))
  have hprod : 0 < (C.val r s - C.val i s) * (C.val r σ - C.val i σ) := by
    rw [e1, e2]
    have : (s - sl C i r) * (C.x r - C.x i) * ((σ - sl C i r) * (C.x r - C.x i)) =
        (C.x r - C.x i) ^ 2 * ((s - sl C i r) * (σ - sl C i r)) := by ring
    rw [this]
    exact mul_pos hsq h
  constructor
  · intro hh
    by_contra h'
    rw [not_lt] at h'
    nlinarith
  · intro hh
    by_contra h'
    rw [not_lt] at h'
    nlinarith

theorem pos_of_window {s σ z ε : ℝ} (hs : |s - σ| < ε) (hz : ε ≤ |z - σ|) :
    0 < (s - z) * (σ - z) := by
  rcases abs_lt.mp hs with ⟨h1, h2⟩
  rcases le_or_gt 0 (z - σ) with h | h
  · rw [abs_of_nonneg h] at hz
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · rw [abs_of_neg h] at hz
    exact mul_pos (by linarith) (by linarith)

/-- A finite set of reals is uniformly separated. -/
theorem exists_sep (F : Finset ℝ) :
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

/-- A finite family of positive reals has a positive lower bound. -/
theorem exists_pos_le [Fintype ι] (f : ι → ℝ) (hf : ∀ r, 0 < f r) : ∃ ε > 0, ∀ r, ε ≤ f r := by
  classical
  by_cases h : (univ : Finset ι).Nonempty
  · refine ⟨(univ.image f).min' (h.image f), ?_,
      fun r => min'_le _ _ (mem_image_of_mem f (mem_univ r))⟩
    obtain ⟨r, -, hr⟩ := mem_image.mp ((univ.image f).min'_mem (h.image f))
    rw [← hr]
    exact hf r
  · exact ⟨1, one_pos, fun r => absurd ⟨r, mem_univ r⟩ h⟩

open Classical in
/-- All tie slopes. -/
noncomputable def tieSlopes [Fintype ι] (C : Sweep ι) : Finset ℝ :=
  (univ : Finset (ι × ι)).image fun ij => sl C ij.1 ij.2

theorem sl_mem_tieSlopes [Fintype ι] (C : Sweep ι) (i j : ι) : sl C i j ∈ tieSlopes C := by
  classical
  unfold tieSlopes
  exact mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩

/-! ### Swap pairs -/

/-- `i, j` is a swap pair with `a` points above: at the tie slope of `i, j` no other point ties
with `i`, and exactly `a` points have a strictly larger value than `i`. -/
def SwapPair [Fintype ι] (C : Sweep ι) (a : ℕ) (i j : ι) : Prop :=
  i ≠ j ∧ (∀ r, r ≠ i → r ≠ j → C.val r (sl C i j) ≠ C.val i (sl C i j)) ∧
    (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)).card = a

theorem SwapPair.not_lt [Fintype ι] {C : Sweep ι} {a : ℕ} {i j i' j' : ι}
    (h : SwapPair C a i j) (h' : SwapPair C a i' j') (hs : sl C i j = sl C i' j') :
    ¬ C.val i (sl C i j) < C.val i' (sl C i j) := by
  classical
  intro hlt
  obtain ⟨-, -, hU⟩ := h
  obtain ⟨hne', -, hU'⟩ := h'
  have hj' : C.val j' (sl C i j) = C.val i' (sl C i j) := by
    rw [hs]; exact val_sl C hne'
  rw [← hs] at hU'
  have hsub : insert i' (insert j'
      (univ.filter fun r => C.val i' (sl C i j) < C.val r (sl C i j))) ⊆
      univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j) := by
    intro r hr
    simp only [mem_insert, mem_filter, mem_univ, true_and] at hr ⊢
    rcases hr with hr | hr | hr
    · rw [hr]; exact hlt
    · rw [hr, hj']; exact hlt
    · exact hlt.trans hr
  have h1 : j' ∉ univ.filter fun r => C.val i' (sl C i j) < C.val r (sl C i j) := by
    simp [hj']
  have h2 : i' ∉ insert j' (univ.filter fun r => C.val i' (sl C i j) < C.val r (sl C i j)) := by
    simp [hne']
  have hc := card_le_card hsub
  rw [card_insert_of_notMem h2, card_insert_of_notMem h1, hU', hU] at hc
  omega

/-- Two swap pairs with the same number of points above and the same tie slope are the same
unordered pair. -/
theorem SwapPair.unique [Fintype ι] {C : Sweep ι} {a : ℕ} {i j i' j' : ι}
    (h : SwapPair C a i j) (h' : SwapPair C a i' j') (hs : sl C i j = sl C i' j') :
    (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := by
  have h1 := h.not_lt h' hs
  have h2 := h'.not_lt h hs.symm
  rw [← hs] at h2
  have heq : C.val i' (sl C i j) = C.val i (sl C i j) := by
    rw [_root_.not_lt] at h1 h2; linarith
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

/-- Near the tie slope of a swap pair `i, j` with `a` points above, `i` has rank at most `a + 1`
exactly when `j` is not above it. -/
theorem SwapPair.marked_iff [Fintype ι] {C : Sweep ι} {a : ℕ} {i j : ι}
    (h : SwapPair C a i j) {ε : ℝ}
    (hsep : ∀ r, sl C i r ≠ sl C i j → ε ≤ |sl C i r - sl C i j|)
    {s : ℝ} (hs : |s - sl C i j| < ε) :
    i ∈ C.marked (a + 1) s ↔ ¬ C.val i s < C.val j s := by
  classical
  obtain ⟨hij, hno, hU⟩ := h
  have hj0 : ¬ C.val i (sl C i j) < C.val j (sl C i j) := by
    rw [val_sl C hij]; exact lt_irrefl _
  have keep : ∀ r, r ≠ j →
      (C.val i s < C.val r s ↔ C.val i (sl C i j) < C.val r (sl C i j)) := by
    intro r hrj
    by_cases hri : r = i
    · rw [hri]
      simp
    have hne : sl C i r ≠ sl C i j := by
      intro e
      apply hno r hri hrj
      have := val_sl C (Ne.symm hri)
      rw [e] at this
      exact this
    exact order_keep C (Ne.symm hri) (pos_of_window hs (hsep r hne))
  have hcard : (univ.filter fun r => C.val i s < C.val r s).card =
      if C.val i s < C.val j s then a + 1 else a := by
    split_ifs with hj
    · have e : (univ.filter fun r => C.val i s < C.val r s) =
          insert j (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)) := by
        ext r
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        by_cases hrj : r = j
        · rw [hrj]; simp [hj]
        · rw [keep r hrj]; simp [hrj]
      rw [e, card_insert_of_notMem, hU]
      simp [hj0]
    · have e : (univ.filter fun r => C.val i s < C.val r s) =
          (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)) := by
        ext r
        simp only [mem_filter, mem_univ, true_and]
        by_cases hrj : r = j
        · rw [hrj]; simp [hj, hj0]
        · exact keep r hrj
      rw [e, hU]
  rw [C.mem_marked, hcard]
  by_cases hj : C.val i s < C.val j s
  · simp only [hj, ↓reduceIte, not_true_eq_false, iff_false]; omega
  · simp only [hj, ↓reduceIte, not_false_eq_true, iff_true]; omega

/-- The first point of a swap pair with `a` points above is active at rank `a + 1` on a small window
around the tie slope. -/
theorem SwapPair.active [Fintype ι] {C : Sweep ι} {a : ℕ} {i j : ι}
    (h : SwapPair C a i j) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r, sl C i r ≠ sl C i j → 2 * δ ≤ |sl C i r - sl C i j|)
    (hgen : ∀ s, |s - sl C i j| = δ → C.Generic s) :
    C.Active (a + 1) (sl C i j - δ) (sl C i j + δ) i := by
  have hlo : |sl C i j - δ - sl C i j| = δ := by
    rw [show sl C i j - δ - sl C i j = -δ by ring, abs_neg, abs_of_pos hδ]
  have hhi : |sl C i j + δ - sl C i j| = δ := by
    rw [show sl C i j + δ - sl C i j = δ by ring, abs_of_pos hδ]
  have m1 := h.marked_iff hsep (s := sl C i j - δ) (by rw [hlo]; linarith)
  have m2 := h.marked_iff hsep (s := sl C i j + δ) (by rw [hhi]; linarith)
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm h.1))
  have v1 := val_sub C h.1 (sl C i j - δ)
  have v2 := val_sub C h.1 (sl C i j + δ)
  rw [show sl C i j - δ - sl C i j = -δ by ring] at v1
  rw [show sl C i j + δ - sl C i j = δ by ring] at v2
  have g1 := hgen _ hlo
  have g2 := hgen _ hhi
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

open Classical in
/-- The tie slopes of the swap pairs with `a` points above. -/
noncomputable def swapSlopes [Fintype ι] (C : Sweep ι) (a : ℕ) : Finset ℝ :=
  ((univ : Finset (ι × ι)).filter fun ij => SwapPair C a ij.1 ij.2).image
    fun ij => sl C ij.1 ij.2

theorem mem_swapSlopes [Fintype ι] {C : Sweep ι} {a : ℕ} {σ : ℝ} :
    σ ∈ swapSlopes C a ↔ ∃ i j, SwapPair C a i j ∧ sl C i j = σ := by
  classical
  unfold swapSlopes
  simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists]

/-- `N` points with `X` tie slopes of swap pairs with `a` points above give `1 / N ∈ AValues X`:
one small window around each such slope, all active at rank `a + 1`. -/
theorem inv_mem_AValues {N : ℕ} (hN : 0 < N) (C : Sweep (Fin N)) (a : ℕ) :
    (1 : ℝ) / N ∈ AValues (swapSlopes C a).card := by
  classical
  obtain ⟨ε, hε, hF⟩ := exists_sep (tieSlopes C)
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hgen : ∀ s0 ∈ tieSlopes C, ∀ s, |s - s0| = δ → C.Generic s := by
    intro s0 hs0 s hs
    apply generic_of_forall_ne
    intro i j _ hab
    have hne : sl C i j ≠ s0 := by
      intro e; rw [← hab, e, sub_self, abs_zero] at hs; linarith
    have := hF _ (sl_mem_tieSlopes C i j) _ hs0 hne
    rw [hab, hs] at this
    linarith
  set H := swapSlopes C a with hH
  let σ : Fin H.card → ℝ := fun t => H.orderEmbOfFin rfl t
  have hσH : ∀ t, σ t ∈ H := fun t => H.orderEmbOfFin_mem rfl t
  have hσmono : StrictMono σ := fun t t' htt => (H.orderEmbOfFin rfl).strictMono htt
  have hσF : ∀ t, σ t ∈ tieSlopes C := by
    intro t
    obtain ⟨i, j, -, e⟩ := mem_swapSlopes.mp (hσH t)
    rw [← e]
    exact sl_mem_tieSlopes C i j
  have habs : ∀ t, |σ t - δ - σ t| = δ ∧ |σ t + δ - σ t| = δ := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [show σ t - δ - σ t = -δ by ring, abs_neg, abs_of_pos hδ]
    · rw [show σ t + δ - σ t = δ by ring, abs_of_pos hδ]
  let I : Intervals C H.card :=
    { u := fun t => σ t - δ
      v := fun t => σ t + δ
      gen_u := fun t => hgen _ (hσF t) _ (habs t).1
      gen_v := fun t => hgen _ (hσF t) _ (habs t).2
      lt := fun t => by linarith
      disj := fun t t' htt => by
        have h1 := hσmono htt
        have h2 := hF _ (hσF t) _ (hσF t') (ne_of_lt h1)
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h1)] at h2
        linarith }
  rw [AValues, Set.mem_ofPred_eq]
  refine ⟨by positivity, N, C, a + 1, I, hN, ?_⟩
  intro t
  obtain ⟨i, j, hv, hs⟩ := mem_swapSlopes.mp (hσH t)
  have hact : C.Active (a + 1) (I.u t) (I.v t) i := by
    show C.Active (a + 1) (σ t - δ) (σ t + δ) i
    rw [← hs]
    exact hv.active hδ
      (fun r hr => by
        have := hF _ (sl_mem_tieSlopes C i r) _ (sl_mem_tieSlopes C i j) hr
        linarith)
      (fun s hs' => hgen _ (sl_mem_tieSlopes C i j) s hs')
  have hpos : 1 ≤ C.activity (a + 1) (I.u t) (I.v t) :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hact⟩⟩
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [one_div_mul_cancel hn]
  exact_mod_cast hpos

/-! ### Marked sets between swaps -/

/-- No three values tie at one slope. -/
def NoTriple (C : Sweep ι) : Prop :=
  ∀ s : ℝ, ∀ i j r : ι, i ≠ j → i ≠ r → j ≠ r → C.val i s = C.val j s → C.val i s ≠ C.val r s

/-- If all tie slopes strictly between the generic slopes `s < t` equal `σ` and the rank-`k`
marked sets at `s` and `t` differ, then `σ` lies in `(s, t)` and is the tie slope of a swap pair
with `k - 1` points above. -/
theorem marked_step [Fintype ι] {C : Sweep ι} (hC : NoTriple C) {k : ℕ} {s t σ : ℝ}
    (hs : C.Generic s) (ht : C.Generic t) (hst : s < t)
    (hone : ∀ i r, i ≠ r → s < sl C i r → sl C i r < t → sl C i r = σ)
    (hne : C.marked k s ≠ C.marked k t) :
    σ ∈ swapSlopes C (k - 1) ∧ s < σ ∧ σ < t := by
  classical
  have hcard : (C.marked k s).card = (C.marked k t).card := by
    rw [C.card_marked hs, C.card_marked ht]
  obtain ⟨i, his, hit⟩ : ∃ i, i ∈ C.marked k s ∧ i ∉ C.marked k t := by
    by_contra hc
    push Not at hc
    exact hne (eq_of_subset_of_card_le (fun r hr => hc r hr) hcard.ge)
  rw [C.mem_marked] at his hit
  -- away from `σ`, the order relative to `i` is the same at all slopes of `[s, t]`
  have hout : ∀ r, r ≠ i → sl C i r ≠ σ → ∀ u, s ≤ u → u ≤ t →
      (C.val i u < C.val r u ↔ C.val i s < C.val r s) := by
    intro r hri hrσ u hsu hut
    have hir : i ≠ r := Ne.symm hri
    have h1 : sl C i r ≠ s := sl_ne_of_generic C hs hir
    have h2 : sl C i r ≠ t := sl_ne_of_generic C ht hir
    have h3 : sl C i r < s ∨ t < sl C i r := by
      by_contra hc
      push Not at hc
      exact hrσ (hone i r hir (lt_of_le_of_ne hc.1 (Ne.symm h1)) (lt_of_le_of_ne hc.2 h2))
    apply order_keep C hir
    rcases h3 with h3 | h3
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  -- a point above `i` at `t` but not at `s`
  obtain ⟨j, hjt, hjs⟩ : ∃ j, C.val i t < C.val j t ∧ ¬ C.val i s < C.val j s := by
    by_contra hc
    push Not at hc
    apply hit
    refine lt_of_le_of_lt (card_le_card ?_) his
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact hc r hr
  have hij : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ hjt
  have hjσ : sl C i j = σ := by
    by_contra hc
    exact hjs ((hout j (Ne.symm hij) hc t hst.le le_rfl).mp hjt)
  subst hjσ
  have hσs : s < sl C i j ∧ sl C i j < t := by
    have h1 : sl C i j ≠ s := sl_ne_of_generic C hs hij
    have h2 : sl C i j ≠ t := sl_ne_of_generic C ht hij
    by_contra hc
    have h3 : sl C i j < s ∨ t < sl C i j := by
      by_contra hc'
      push Not at hc'
      exact hc ⟨lt_of_le_of_ne hc'.1 (Ne.symm h1), lt_of_le_of_ne hc'.2 h2⟩
    have hp : 0 < (t - sl C i j) * (s - sl C i j) := by
      rcases h3 with h3 | h3
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact hjs ((order_keep C hij hp).mp hjt)
  have hno : ∀ r, r ≠ i → r ≠ j → C.val r (sl C i j) ≠ C.val i (sl C i j) := by
    intro r hri hrj e
    exact hC (sl C i j) i j r hij (Ne.symm hri) (fun h => hrj h.symm) (val_sl C hij).symm e.symm
  have hrσ : ∀ r, r ≠ i → r ≠ j → sl C i r ≠ sl C i j := by
    intro r hri hrj e
    apply hno r hri hrj
    have := val_sl C (Ne.symm hri)
    rw [e] at this
    exact this
  have hAs : (univ.filter fun r => C.val i s < C.val r s) =
      univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j) := by
    ext r
    simp only [mem_filter, mem_univ, true_and]
    by_cases hri : r = i
    · rw [hri]; simp
    by_cases hrj : r = j
    · rw [hrj, val_sl C hij]
      simp only [lt_self_iff_false, iff_false]
      exact hjs
    · exact (hout r hri (hrσ r hri hrj) _ hσs.1.le hσs.2.le).symm
  have hAt : (univ.filter fun r => C.val i t < C.val r t) =
      insert j (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)) := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hrj : r = j
    · rw [hrj]; simp [hjt]
    by_cases hri : r = i
    · rw [hri]; simp [hij]
    · rw [hout r hri (hrσ r hri hrj) t hst.le le_rfl,
        ← hout r hri (hrσ r hri hrj) _ hσs.1.le hσs.2.le]
      simp [hrj]
  have hjA : j ∉ univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j) := by
    simp [val_sl C hij]
  rw [hAs] at his
  rw [hAt, card_insert_of_notMem hjA] at hit
  refine ⟨mem_swapSlopes.mpr ⟨i, j, ⟨hij, hno, ?_⟩, rfl⟩, hσs⟩
  omega

/-- Between two generic slopes `s < t` with no tie slope of a swap pair with `k - 1` points above
strictly between them, the rank-`k` marked set does not change. -/
theorem marked_eq [Fintype ι] {C : Sweep ι} (hC : NoTriple C) (k : ℕ) {t : ℝ}
    (ht : C.Generic t) :
    ∀ n : ℕ, ∀ s : ℝ, ((tieSlopes C).filter fun z => s < z ∧ z < t).card = n →
      C.Generic s → s < t → (∀ σ ∈ swapSlopes C (k - 1), ¬ (s < σ ∧ σ < t)) →
      C.marked k s = C.marked k t := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hn hs hst hno
  by_cases hTe : ((tieSlopes C).filter fun z => s < z ∧ z < t).Nonempty
  · set T := (tieSlopes C).filter fun z => s < z ∧ z < t with hT
    set σ₀ := T.min' hTe with hσ₀
    have hσ₀T : σ₀ ∈ T := T.min'_mem hTe
    have hσ₀' : s < σ₀ ∧ σ₀ < t := (mem_filter.mp hσ₀T).2
    set U := insert t (T.erase σ₀) with hU
    have hUne : U.Nonempty := insert_nonempty _ _
    set t' := U.min' hUne with ht'
    have ht't : t' ≤ t := U.min'_le t (mem_insert_self _ _)
    have hσt' : σ₀ < t' := by
      have h := U.min'_mem hUne
      rcases mem_insert.mp h with h | h
      · rw [ht', h]; exact hσ₀'.2
      · exact lt_of_le_of_ne (T.min'_le _ (mem_of_mem_erase h)) (Ne.symm (ne_of_mem_erase h))
    have hgap : ∀ z ∈ tieSlopes C, s < z → z < t' → z = σ₀ := by
      intro z hz hsz hzt
      by_contra hne
      have hzT : z ∈ T := mem_filter.mpr ⟨hz, hsz, lt_of_lt_of_le hzt ht't⟩
      have : t' ≤ z := U.min'_le z (mem_insert_of_mem (mem_erase.mpr ⟨hne, hzT⟩))
      linarith
    obtain ⟨u, hu⟩ : ∃ u, u = (σ₀ + t') / 2 := ⟨_, rfl⟩
    have hσu : σ₀ < u := by rw [hu]; linarith
    have hut' : u < t' := by rw [hu]; linarith
    have hsu : s < u := by linarith [hσ₀'.1]
    have hut : u < t := lt_of_lt_of_le hut' ht't
    have hgu : C.Generic u := by
      apply generic_of_forall_ne
      intro i j _ e
      have := hgap _ (sl_mem_tieSlopes C i j) (by rw [e]; exact hsu) (by rw [e]; exact hut')
      rw [e] at this
      linarith
    have h1 : C.marked k s = C.marked k u := by
      by_contra hne
      obtain ⟨hmem, -, -⟩ := marked_step hC hs hgu hsu (σ := σ₀)
        (fun i r _ h1 h2 => hgap _ (sl_mem_tieSlopes C i r) h1 (lt_trans h2 hut')) hne
      exact hno σ₀ hmem hσ₀'
    have h2 : C.marked k u = C.marked k t := by
      refine ih _ ?_ u rfl hgu hut (fun σ hσ hc => hno σ hσ ⟨lt_trans hsu hc.1, hc.2⟩)
      rw [← hn]
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · refine ⟨σ₀, hσ₀T, fun h => ?_⟩
        have := (mem_filter.mp h).2.1
        linarith
      · intro z hz
        have hz' := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz'.1, lt_trans hsu hz'.2.1, hz'.2.2⟩
    exact h1.trans h2
  · by_contra hne
    obtain ⟨-, hσ1, -⟩ := marked_step hC hs ht hst (σ := s)
      (fun i r _ h1 h2 =>
        (hTe ⟨sl C i r, mem_filter.mpr ⟨sl_mem_tieSlopes C i r, h1, h2⟩⟩).elim) hne
    exact lt_irrefl _ hσ1

/-- The rank-`k` marked sets at generic slopes are at most one more than the tie slopes of swap
pairs with `k - 1` points above. -/
theorem exists_markedSets [Fintype ι] {C : Sweep ι} (hC : NoTriple C) (k : ℕ) :
    ∃ M : Finset (Finset ι), M.card ≤ (swapSlopes C (k - 1)).card + 1 ∧
      ∀ s, C.Generic s → C.marked k s ∈ M := by
  classical
  set H := swapSlopes C (k - 1) with hH
  have same : ∀ a b, C.Generic a → C.Generic b → a < b →
      (H.filter fun σ => σ < a).card = (H.filter fun σ => σ < b).card →
      C.marked k a = C.marked k b := by
    intro a b ha hb hab hg
    refine marked_eq hC k hb _ a rfl ha hab ?_
    intro σ hσ hc
    have : (H.filter fun σ => σ < a).card < (H.filter fun σ => σ < b).card := by
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · exact ⟨σ, mem_filter.mpr ⟨hσ, hc.2⟩,
          fun h => absurd (mem_filter.mp h).2 (not_lt.mpr hc.1.le)⟩
      · intro z hz
        exact mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 hab⟩
    omega
  let pick : ℕ → Finset ι := fun c =>
    if h : ∃ s, C.Generic s ∧ (H.filter fun σ => σ < s).card = c then C.marked k h.choose
    else ∅
  refine ⟨(range (H.card + 1)).image pick, card_image_le.trans (card_range _).le, ?_⟩
  intro s hs
  have hex : ∃ s', C.Generic s' ∧
      (H.filter fun σ => σ < s').card = (H.filter fun σ => σ < s).card := ⟨s, hs, rfl⟩
  refine mem_image.mpr ⟨(H.filter fun σ => σ < s).card,
    mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _)), ?_⟩
  show (if h : ∃ s', C.Generic s' ∧ (H.filter fun σ => σ < s').card =
      (H.filter fun σ => σ < s).card then C.marked k h.choose else ∅) = C.marked k s
  rw [dite_eq_left hex]
  obtain ⟨hg', hgs⟩ := hex.choose_spec
  rcases lt_trichotomy hex.choose s with h | h | h
  · exact same _ _ hg' hs h hgs
  · rw [h]
  · exact (same _ _ hs hg' h hgs.symm).symm

end KSets

end Halving
