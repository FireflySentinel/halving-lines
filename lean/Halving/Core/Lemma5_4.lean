module

public import Halving.Core.Power

/-!
# Lemma 5.4 (shallow rank estimate)

Proof (paper, Lemma 5.4).
Let `M₀` be the marked set at the start `t₀` of the parent interval and `U₀` its complement.
Throughout the parent interval `M(t) ∩ U₀` and `M₀ \ M(t)` have mass at most the endpoint distance
`w`; in particular a single step has activity at most `4w`.  For a sub-interval `J = [a, b]` let
`f_J` be the mass of the points whose first change in the parent interval occurs during a step
of `J` (in Lean `act t₀ b - act t₀ a`); then `s_J ≤ f_J + 4w`.  Put `T = max(w, u)`.  If
`T ≥ s_*` use (2.1); if `w = 0` there is no activity.  Otherwise cut the parent into pieces,
ending each when the mass of first changes in it reaches `T` or the parent ends: at most
`1 + s_*/T` pieces, each with first changes of mass at most `T + 4w`, hence activity at most
`9T`; (2.1) within each piece, and at most one of the disjoint intervals straddles each cut.
-/

@[expose] public section

namespace Halving

open Finset

namespace Lemma5_4Aux

lemma affine_conv {s0 s1 s2 xi yi xj yj : ℝ} (h01 : s0 ≤ s1) (h12 : s1 ≤ s2)
    (hA : s0 * xj - yj < s0 * xi - yi) (hC : s2 * xj - yj < s2 * xi - yi) :
    s1 * xj - yj < s1 * xi - yi := by
  rcases le_total xj xi with h | h
  · have : s0 * (xi - xj) ≤ s1 * (xi - xj) := mul_le_mul_of_nonneg_right h01 (sub_nonneg.2 h)
    nlinarith
  · have : s2 * (xi - xj) ≤ s1 * (xi - xj) := mul_le_mul_of_nonpos_right h12 (sub_nonpos.2 h)
    nlinarith

/-- Affinity: if `j` is at least as high as `i` at the middle slope, it is at least as high at
one of the two outer slopes. -/
lemma affine_conv_le {s0 s1 s2 xi yi xj yj : ℝ} (h01 : s0 ≤ s1) (h12 : s1 ≤ s2)
    (h : s1 * xi - yi ≤ s1 * xj - yj) :
    s0 * xi - yi ≤ s0 * xj - yj ∨ s2 * xi - yi ≤ s2 * xj - yj := by
  by_contra hc
  push_neg at hc
  have := affine_conv h01 h12 hc.1 hc.2
  linarith

section TSysLemmas

open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : TSys ι n)

lemma mass_nonneg (hv : T.Valid) (U : Finset ι) : 0 ≤ T.mass U :=
  sum_nonneg fun i _ => hv.hμ i

lemma mass_mono (hv : T.Valid) {U V : Finset ι} (h : U ⊆ V) : T.mass U ≤ T.mass V :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => hv.hμ i

lemma mass_union_le (hv : T.Valid) (U V : Finset ι) : T.mass (U ∪ V) ≤ T.mass U + T.mass V := by
  unfold TSys.mass
  have h1 : ∑ i ∈ U ∪ V, T.μ i + ∑ i ∈ U ∩ V, T.μ i = ∑ i ∈ U, T.μ i + ∑ i ∈ V, T.μ i :=
    sum_union_inter
  have h0 : 0 ≤ ∑ i ∈ U ∩ V, T.μ i := sum_nonneg fun i _ => hv.hμ i
  linarith

lemma act_nonneg (hv : T.Valid) (a b : Fin n) : 0 ≤ T.act a b := mass_nonneg T hv _

lemma activeOn_mono {a b a' b' : Fin n} (ha : a' ≤ a) (hb : b ≤ b') {i : ι}
    (h : T.ActiveOn a b i) : T.ActiveOn a' b' i := by
  obtain ⟨t, t', h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨t, t', ha.trans h1, h2.trans hb, ha.trans h3, h4.trans hb, h5, h6⟩

lemma act_self (a : Fin n) : T.act a a = 0 := by
  unfold TSys.act TSys.mass
  apply sum_eq_zero
  intro i hi
  rw [mem_filter] at hi
  obtain ⟨t, t', h1, h2, h3, h4, h5, h6⟩ := hi.2
  have e1 : t = a := le_antisymm h2 h1
  have e2 : t' = a := le_antisymm h4 h3
  subst e1 e2
  exact absurd h5 h6

lemma mass_sdiff_comm {U V : Finset ι} (h : T.mass U = T.mass V) :
    T.mass (U \ V) = T.mass (V \ U) := by
  unfold TSys.mass at *
  have e1 := sum_inter_add_sum_sdiff U V T.μ
  have e2 := sum_inter_add_sum_sdiff V U T.μ
  rw [inter_comm] at e2
  linarith

lemma exists_of_mass_lt (hv : T.Valid) {U V : Finset ι} (h : T.mass V < T.mass U) :
    ∃ i ∈ U, i ∉ V := by
  by_contra hne
  push_neg at hne
  exact absurd (mass_mono T hv (fun i hi => hne i hi)) (not_le.2 h)

/-- The mass of `M(t) ∩ U₀` never exceeds its value at the end of the parent interval. -/
lemma mass_gain_le (hv : T.Valid) (hrank : T.FixedRank) {t₀ t t₁ : Fin n} (h0 : t₀ ≤ t)
    (h1 : t ≤ t₁) :
    T.mass (T.markedSet t \ T.markedSet t₀) ≤ T.mass (T.markedSet t₁ \ T.markedSet t₀) := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨P, hP1, hP2⟩ := exists_of_mass_lt T hv hlt
  have hcomm : ∀ t', T.mass (T.markedSet t' \ T.markedSet t₀) =
      T.mass (T.markedSet t₀ \ T.markedSet t') := fun t' => mass_sdiff_comm T (hrank t' t₀)
  rw [hcomm t, hcomm t₁] at hlt
  obtain ⟨Q, hQ1, hQ2⟩ := exists_of_mass_lt T hv hlt
  simp only [TSys.markedSet, mem_sdiff, mem_filter, mem_univ, true_and] at hP1 hP2 hQ1 hQ2
  have hP3 : ¬ T.Mk t₁ P := fun h => hP2 ⟨h, hP1.2⟩
  have hQ3 : T.Mk t₁ Q := by
    by_contra h
    exact hQ2 ⟨hQ1.1, h⟩
  have hPt := hP1.1
  have hP0 := hP1.2
  have hQ0 := hQ1.1
  have hQt := hQ1.2
  simp only [TSys.Mk, not_lt] at hPt hP0 hP3 hQ0 hQt hQ3
  have := affine_conv (hv.hs.monotone h0) (hv.hs.monotone h1) (xi := T.x Q) (yi := T.y Q)
    (xj := T.x P) (yj := T.y P) (by linarith) (by linarith)
  linarith

/-- `M(t) ∩ U₀` has mass at most `w` throughout the parent interval. -/
lemma gain_le_dist (hv : T.Valid) (hrank : T.FixedRank) {t₀ t t₁ : Fin n} (h0 : t₀ ≤ t)
    (h1 : t ≤ t₁) : T.mass (T.markedSet t \ T.markedSet t₀) ≤ T.dist t₀ t₁ :=
  (mass_gain_le T hv hrank h0 h1).trans_eq (mass_sdiff_comm T (hrank t₁ t₀))

/-- `M₀ \ M(t)` has mass at most `w` throughout the parent interval. -/
lemma loss_le_dist (hv : T.Valid) (hrank : T.FixedRank) {t₀ t t₁ : Fin n} (h0 : t₀ ≤ t)
    (h1 : t ≤ t₁) : T.mass (T.markedSet t₀ \ T.markedSet t) ≤ T.dist t₀ t₁ := by
  rw [← mass_sdiff_comm T (hrank t t₀)]
  exact gain_le_dist T hv hrank h0 h1

lemma mem_markedSet_iff (t : Fin n) (i : ι) : i ∈ T.markedSet t ↔ T.Mk t i := by
  simp [TSys.markedSet]

/-- If every point of `X ⊆ S` has `S`-mass at most `c` at or above it (for the values `v`),
then `X` has mass at most `c`: compare with the lowest point of `X`. -/
lemma mass_le_of_top (hv : T.Valid) {S X : Finset ι} (hXS : X ⊆ S) (v : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ P ∈ X, T.mass (S.filter (fun Q => v P ≤ v Q)) ≤ c) :
    T.mass X ≤ c := by
  rcases X.eq_empty_or_nonempty with hX | hX
  · rw [hX]
    unfold TSys.mass
    rw [sum_empty]
    exact hc
  obtain ⟨P, hP, hmin⟩ := X.exists_min_image v hX
  refine le_trans (mass_mono T hv ?_) (h P hP)
  intro Q hQ
  exact mem_filter.2 ⟨hXS hQ, hmin Q hQ⟩

/-- With `w = 0` there is no activity. -/
lemma act_eq_zero (hv : T.Valid) (hrank : T.FixedRank) {t₀ t₁ : Fin n}
    (hw : T.dist t₀ t₁ = 0) : T.act t₀ t₁ = 0 := by
  refine le_antisymm ?_ (act_nonneg T hv _ _)
  unfold TSys.act TSys.mass
  apply sum_nonpos
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi
  obtain ⟨t, t', h1, h2, h3, h4, h5, h6⟩ := hi
  by_cases hm : T.Mk t₀ i
  · have hmem : i ∈ T.markedSet t₀ \ T.markedSet t' :=
      mem_sdiff.2 ⟨(mem_markedSet_iff T _ _).2 hm, fun h => h6 ((mem_markedSet_iff T _ _).1 h)⟩
    exact (single_le_sum (fun j _ => hv.hμ j) hmem).trans
      ((loss_le_dist T hv hrank h3 h4).trans_eq hw)
  · have hmem : i ∈ T.markedSet t \ T.markedSet t₀ :=
      mem_sdiff.2 ⟨(mem_markedSet_iff T _ _).2 h5, fun h => hm ((mem_markedSet_iff T _ _).1 h)⟩
    exact (single_le_sum (fun j _ => hv.hμ j) hmem).trans
      ((gain_le_dist T hv hrank h1 h2).trans_eq hw)

/-- Activity is subadditive: `act t₀ b ≤ act t₀ a + act a b`.  In particular the first
changes during `[a, b]` have mass at most the activity of `[a, b]`. -/
lemma act_le_add (hv : T.Valid) {t₀ a b : Fin n} (h0 : t₀ ≤ a) (hab : a ≤ b) :
    T.act t₀ b ≤ T.act t₀ a + T.act a b := by
  have hsub : univ.filter (T.ActiveOn t₀ b) ⊆
      univ.filter (T.ActiveOn t₀ a) ∪ univ.filter (T.ActiveOn a b) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
    obtain ⟨t, t', h1, h2, h3, h4, h5, h6⟩ := hi
    by_cases hma : T.Mk a i
    · rcases le_total t' a with h | h
      · exact Or.inl ⟨a, t', h0, le_rfl, h3, h, hma, h6⟩
      · exact Or.inr ⟨a, t', le_rfl, hab, h, h4, hma, h6⟩
    · rcases le_total t a with h | h
      · exact Or.inl ⟨t, a, h1, h, h0, le_rfl, h5, hma⟩
      · exact Or.inr ⟨t, a, h, h2, le_rfl, hab, h5, hma⟩
  exact (mass_mono T hv hsub).trans (mass_union_le T hv _ _)

/-- A single step has activity at most `4w`. -/
lemma act_step_le (hv : T.Valid) (hrank : T.FixedRank) {t₀ a b t₁ : Fin n} (h0 : t₀ ≤ a)
    (hab : a ≤ b) (h1 : b ≤ t₁) (hb : b.val ≤ a.val + 1) :
    T.act a b ≤ 4 * T.dist t₀ t₁ := by
  have hstep : ∀ t, a ≤ t → t ≤ b → t = a ∨ t = b := by
    intro t ht1 ht2
    rw [Fin.le_def] at ht1 ht2
    rcases Nat.lt_or_ge a.val t.val with h | h
    · exact Or.inr (Fin.ext (by omega))
    · exact Or.inl (Fin.ext (by omega))
  have hsub : univ.filter (T.ActiveOn a b) ⊆
      ((T.markedSet a \ T.markedSet t₀) ∪ (T.markedSet b \ T.markedSet t₀)) ∪
        ((T.markedSet t₀ \ T.markedSet a) ∪ (T.markedSet t₀ \ T.markedSet b)) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨t, t', ht1, ht2, ht3, ht4, hm, hnm⟩ := hi
    simp only [mem_union, mem_sdiff, mem_markedSet_iff]
    by_cases h0i : T.Mk t₀ i
    · rcases hstep t' ht3 ht4 with h | h
      · rw [h] at hnm
        exact Or.inr (Or.inl ⟨h0i, hnm⟩)
      · rw [h] at hnm
        exact Or.inr (Or.inr ⟨h0i, hnm⟩)
    · rcases hstep t ht1 ht2 with h | h
      · rw [h] at hm
        exact Or.inl (Or.inl ⟨hm, h0i⟩)
      · rw [h] at hm
        exact Or.inl (Or.inr ⟨hm, h0i⟩)
  have hg1 := gain_le_dist T hv hrank h0 (hab.trans h1)
  have hg2 := gain_le_dist T hv hrank (h0.trans hab) h1
  have hl1 := loss_le_dist T hv hrank h0 (hab.trans h1)
  have hl2 := loss_le_dist T hv hrank (h0.trans hab) h1
  have hu := (mass_union_le T hv _ _).trans
    (add_le_add (mass_union_le T hv (T.markedSet a \ T.markedSet t₀)
      (T.markedSet b \ T.markedSet t₀))
      (mass_union_le T hv (T.markedSet t₀ \ T.markedSet a) (T.markedSet t₀ \ T.markedSet b)))
  have := (mass_mono T hv hsub).trans hu
  unfold TSys.act
  linarith

/-- **The claim** `s_J ≤ f_J + 4w`: here `J = [a, b]` and `f_J = act t₀ b - act t₀ a` is the mass
of the points whose first change in the parent interval `[t₀, t₁]` occurs during a step of `J`.
A point of `U₀` active in `J` that has changed before `J` is marked at a state `t₁' ≤ a` and
at a state `t₂' ∈ J`; any point of `U₀` ahead of it at `a` is ahead of it at `t₁'` or `t₂'`
(affinity), so it is among the first `2w` of `U₀` at `a`; the same on `M₀` in reverse order. -/
lemma act_le_first (hv : T.Valid) (hrank : T.FixedRank) {t₀ a b t₁ : Fin n} (h0 : t₀ ≤ a)
    (hab : a ≤ b) (h1 : b ≤ t₁) :
    T.act a b ≤ T.act t₀ b - T.act t₀ a + 4 * T.dist t₀ t₁ := by
  have hw0 : 0 ≤ T.dist t₀ t₁ := mass_nonneg T hv _
  have hmono := hv.hs.monotone
  -- the first changes in `J`
  have hF : T.mass (univ.filter (T.ActiveOn t₀ b) \ univ.filter (T.ActiveOn t₀ a)) =
      T.act t₀ b - T.act t₀ a := by
    have hs : univ.filter (T.ActiveOn t₀ a) ⊆ univ.filter (T.ActiveOn t₀ b) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact activeOn_mono T le_rfl hab hi
    unfold TSys.act TSys.mass
    rw [sum_sdiff_eq_sub hs]
  -- points of `U₀` active in `J` that have changed before `J`
  have hXU : T.mass (univ.filter (fun i => T.ActiveOn a b i ∧ T.ActiveOn t₀ a i ∧ ¬ T.Mk t₀ i))
      ≤ 2 * T.dist t₀ t₁ := by
    refine mass_le_of_top T hv (S := univ.filter (fun i => ¬ T.Mk t₀ i)) ?_
      (fun i => T.s a * T.x i - T.y i) (by linarith) ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.2.2
    · intro P hP
      simp only [mem_filter, mem_univ, true_and] at hP
      obtain ⟨⟨t2, _, h21, h22, _, _, hm2, _⟩, ⟨t1, _, h11, h12, _, _, hm1, _⟩, _⟩ := hP
      have hsub : (univ.filter (fun i => ¬ T.Mk t₀ i)).filter
          (fun Q => T.s a * T.x P - T.y P ≤ T.s a * T.x Q - T.y Q) ⊆
          (T.markedSet t1 \ T.markedSet t₀) ∪ (T.markedSet t2 \ T.markedSet t₀) := by
        intro Q hQ
        simp only [mem_filter, mem_univ, true_and] at hQ
        simp only [mem_union, mem_sdiff, mem_markedSet_iff]
        unfold TSys.Mk at hm1 hm2 ⊢
        rcases affine_conv_le (hmono h12) (hmono h21) hQ.2 with h | h
        · exact Or.inl ⟨by linarith, hQ.1⟩
        · exact Or.inr ⟨by linarith, hQ.1⟩
      have hg1 := gain_le_dist T hv hrank h11 (h12.trans (hab.trans h1))
      have hg2 := gain_le_dist T hv hrank (h0.trans h21) (h22.trans h1)
      have := (mass_mono T hv hsub).trans (mass_union_le T hv _ _)
      linarith
  -- points of `M₀` active in `J` that have changed before `J`
  have hXM : T.mass (univ.filter (fun i => T.ActiveOn a b i ∧ T.ActiveOn t₀ a i ∧ T.Mk t₀ i))
      ≤ 2 * T.dist t₀ t₁ := by
    refine mass_le_of_top T hv (S := univ.filter (fun i => T.Mk t₀ i)) ?_
      (fun i => -(T.s a * T.x i - T.y i)) (by linarith) ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.2.2
    · intro P hP
      simp only [mem_filter, mem_univ, true_and] at hP
      obtain ⟨⟨_, t2, _, _, h21, h22, _, hm2⟩, ⟨_, t1, _, _, h11, h12, _, hm1⟩, _⟩ := hP
      have hsub : (univ.filter (fun i => T.Mk t₀ i)).filter
          (fun Q => -(T.s a * T.x P - T.y P) ≤ -(T.s a * T.x Q - T.y Q)) ⊆
          (T.markedSet t₀ \ T.markedSet t1) ∪ (T.markedSet t₀ \ T.markedSet t2) := by
        intro Q hQ
        simp only [mem_filter, mem_univ, true_and] at hQ
        simp only [mem_union, mem_sdiff, mem_markedSet_iff]
        have hQ2 : T.s a * T.x Q - T.y Q ≤ T.s a * T.x P - T.y P := by linarith [hQ.2]
        unfold TSys.Mk at hm1 hm2 ⊢
        push_neg at hm1 hm2 ⊢
        rcases affine_conv_le (hmono h12) (hmono h21) hQ2 with h | h
        · exact Or.inl ⟨hQ.1, by linarith⟩
        · exact Or.inr ⟨hQ.1, by linarith⟩
      have hl1 := loss_le_dist T hv hrank h11 (h12.trans (hab.trans h1))
      have hl2 := loss_le_dist T hv hrank (h0.trans h21) (h22.trans h1)
      have := (mass_mono T hv hsub).trans (mass_union_le T hv _ _)
      linarith
  have hsub : univ.filter (T.ActiveOn a b) ⊆
      (univ.filter (T.ActiveOn t₀ b) \ univ.filter (T.ActiveOn t₀ a)) ∪
        (univ.filter (fun i => T.ActiveOn a b i ∧ T.ActiveOn t₀ a i ∧ ¬ T.Mk t₀ i) ∪
          univ.filter (fun i => T.ActiveOn a b i ∧ T.ActiveOn t₀ a i ∧ T.Mk t₀ i)) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp only [mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
    by_cases hc : T.ActiveOn t₀ a i
    · by_cases hm : T.Mk t₀ i
      · exact Or.inr (Or.inr ⟨hi, hc, hm⟩)
      · exact Or.inr (Or.inl ⟨hi, hc, hm⟩)
    · exact Or.inl ⟨activeOn_mono T h0 le_rfl hi, hc⟩
  have h1' := (mass_mono T hv hsub).trans ((mass_union_le T hv _ _).trans
    (add_le_add le_rfl (mass_union_le T hv _ _)))
  rw [hF] at h1'
  unfold TSys.act at h1' ⊢
  linarith

end TSysLemmas

/-! ## The pieces of the parent interval -/

open Classical in
/-- End of the piece starting at `c`: the first state `d ∈ [c, t₁]` at which the mass `φ d - φ c`
of the first changes since `c` reaches `W`, or `t₁` if there is none. -/
noncomputable def nextCut {n : ℕ} (φ : Fin n → ℝ) (W : ℝ) (t₁ c : Fin n) : Fin n :=
  if h : (univ.filter (fun d => c ≤ d ∧ d ≤ t₁ ∧ φ c + W ≤ φ d)).Nonempty then
    (univ.filter (fun d => c ≤ d ∧ d ≤ t₁ ∧ φ c + W ≤ φ d)).min' h
  else t₁

section Cuts

open Classical

variable {n : ℕ} (φ : Fin n → ℝ) (W : ℝ) (t₁ : Fin n)

lemma nextCut_mem {c : Fin n} (hc : c ≤ t₁) :
    c ≤ nextCut φ W t₁ c ∧ nextCut φ W t₁ c ≤ t₁ := by
  unfold nextCut
  split_ifs with h
  · have hm := (mem_filter.1 (min'_mem _ h)).2
    exact ⟨hm.1, hm.2.1⟩
  · exact ⟨hc, le_rfl⟩

lemma nextCut_spec (c : Fin n) :
    nextCut φ W t₁ c = t₁ ∨ φ c + W ≤ φ (nextCut φ W t₁ c) := by
  unfold nextCut
  split_ifs with h
  · exact Or.inr (mem_filter.1 (min'_mem _ h)).2.2.2
  · exact Or.inl rfl

lemma lt_nextCut {c d : Fin n} (hcd : c ≤ d) (hd : d < nextCut φ W t₁ c) (hdt : d ≤ t₁) :
    φ d < φ c + W := by
  by_contra hle
  push_neg at hle
  unfold nextCut at hd
  split_ifs at hd with h
  · exact absurd hd (not_lt.2 (min'_le _ d (mem_filter.2 ⟨mem_univ _, hcd, hdt, hle⟩)))
  · exact h ⟨d, mem_filter.2 ⟨mem_univ _, hcd, hdt, hle⟩⟩

lemma nextCut_self : nextCut φ W t₁ t₁ = t₁ :=
  le_antisymm (nextCut_mem φ W t₁ le_rfl).2 (nextCut_mem φ W t₁ le_rfl).1

end Cuts

/-- Clamp a family of state intervals into `[a, b]`. -/
def clampI {n l : ℕ} (I : SIntervals n l) (a b : Fin n) : SIntervals n l where
  t₀ j := max a (min b (I.t₀ j))
  t₁ j := max a (min b (I.t₁ j))
  le j := max_le_max le_rfl (min_le_min le_rfl (I.le j))
  disj j j' h := max_le_max le_rfl (min_le_min le_rfl (I.disj j j' h))

lemma inside_clampI {n l : ℕ} (I : SIntervals n l) {a b : Fin n} (hab : a ≤ b) :
    TSys.Inside (clampI I a b) a b :=
  fun _ => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

end Lemma5_4Aux

/-! ## Lemma 5.4 (shallow rank) -/

/-- **Lemma 5.4**: if all sub-interval activities are at most `u` and the parent has endpoint
distance `w`, then `∑_J s_J^q ≤ C_q s_* max(w,u)^{q-1}`. -/
theorem lemma5_4_shallow {q : ℝ} (hq : 1 / dExp < q) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : TSys ι n),
      T.Valid → T.Rat → T.FixedRank → ∀ {l : ℕ} (I : SIntervals n l) {t₀ t₁ : Fin n},
      t₀ ≤ t₁ → TSys.Inside I t₀ t₁ → ∀ u : ℝ, (∀ j, T.act (I.t₀ j) (I.t₁ j) ≤ u) →
      ∑ j, T.act (I.t₀ j) (I.t₁ j) ^ q ≤
        Cq * T.act t₀ t₁ * max (T.dist t₀ t₁) u ^ (q - 1) := by
  have hd0 : 0 < dExp := lt_of_lt_of_le (by norm_num) half_le_dExp
  have hq1 : 1 < q := by
    have h1 : 1 ≤ 1 / dExp := by
      rw [le_div_iff₀ hd0, one_mul]
      exact dExp_le_one
    linarith
  obtain ⟨C0, hC0, h4⟩ := sum_act_rpow_le hq
  have h9 : (0:ℝ) < 9 ^ q := Real.rpow_pos_of_pos (by norm_num) q
  refine ⟨1 + 2 * C0 * 9 ^ q, by positivity, ?_⟩
  intro ι _ _ n T hv hrat hrank l I t₀ t₁ h01 hin u hu
  classical
  set s := T.act t₀ t₁ with hs_def
  set w := T.dist t₀ t₁ with hw_def
  set W := max w u with hW_def
  have hs0 : 0 ≤ s := Lemma5_4Aux.act_nonneg T hv _ _
  have hw0 : 0 ≤ w := Lemma5_4Aux.mass_nonneg T hv _
  have hwW : w ≤ W := le_max_left _ _
  have hW0 : 0 ≤ W := hw0.trans hwW
  have hJ0 : ∀ j, 0 ≤ T.act (I.t₀ j) (I.t₁ j) := fun j => Lemma5_4Aux.act_nonneg T hv _ _
  have hJW : ∀ j, T.act (I.t₀ j) (I.t₁ j) ≤ W := fun j => (hu j).trans (le_max_right _ _)
  have h9' : (1:ℝ) ≤ 9 ^ q := Real.one_le_rpow (by norm_num) (by linarith)
  have hC1 : C0 ≤ 1 + 2 * C0 * 9 ^ q := by nlinarith [mul_le_mul_of_nonneg_left h9' hC0.le]
  rcases le_or_gt s W with hsW | hsW
  · -- `T ≥ s_*`: (2.1) directly
    have hb := h4 T hv hrat hrank I hin
    have e : s ^ q = s * s ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [Real.rpow_add' hs0 (by linarith : (1:ℝ) + (q - 1) ≠ 0), Real.rpow_one]
    have hsq : s ^ (q - 1) ≤ W ^ (q - 1) := Real.rpow_le_rpow hs0 hsW (by linarith)
    calc ∑ j, T.act (I.t₀ j) (I.t₁ j) ^ q ≤ C0 * s ^ q := hb
      _ = C0 * s * s ^ (q - 1) := by rw [e]; ring
      _ ≤ C0 * s * W ^ (q - 1) := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC0.le hs0)
      _ ≤ (1 + 2 * C0 * 9 ^ q) * s * W ^ (q - 1) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hW0 _)
          exact mul_le_mul_of_nonneg_right hC1 hs0
  -- `w = 0`: there is no activity
  have hwpos : 0 < w := by
    rcases eq_or_lt_of_le hw0 with h | h
    · have h0 : T.act t₀ t₁ = 0 := Lemma5_4Aux.act_eq_zero T hv hrank (t₀ := t₀) (t₁ := t₁) h.symm
      linarith [hs_def]
    · exact h
  have hW : 0 < W := hwpos.trans_le hwW
  -- `φ t`: the mass of the points whose first change in the parent interval is at or before `t`
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → ℝ, ∀ t, φ t = T.act t₀ t := ⟨_, fun _ => rfl⟩
  have hφ0 : φ t₀ = 0 := by rw [hφ, Lemma5_4Aux.act_self]
  have hφs : ∀ t, t ≤ t₁ → φ t ≤ s := by
    intro t ht
    rw [hφ, hs_def]
    apply Lemma5_4Aux.mass_mono T hv
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact Lemma5_4Aux.activeOn_mono T le_rfl ht hi
  -- cut the parent into pieces `[c k, c (k + 1)]`, ending each when the mass of first changes in
  -- it reaches `T = W` or the parent ends
  obtain ⟨c, hc0, hcS⟩ : ∃ c : ℕ → Fin n, c 0 = t₀ ∧
      ∀ k, c (k + 1) = Lemma5_4Aux.nextCut φ W t₁ (c k) :=
    ⟨fun k => (Lemma5_4Aux.nextCut φ W t₁)^[k] t₀, rfl, fun k => Function.iterate_succ_apply' _ _ _⟩
  have hcI : ∀ k, t₀ ≤ c k ∧ c k ≤ t₁ := by
    intro k
    induction k with
    | zero => rw [hc0]; exact ⟨le_rfl, h01⟩
    | succ k ih =>
      rw [hcS]
      have := Lemma5_4Aux.nextCut_mem φ W t₁ ih.2
      exact ⟨ih.1.trans this.1, this.2⟩
  have hcmono : ∀ k, c k ≤ c (k + 1) := fun k => by
    rw [hcS]
    exact (Lemma5_4Aux.nextCut_mem φ W t₁ (hcI k).2).1
  -- each piece but the last has first changes of mass at least `T`
  have hcnt : ∀ k, c k ≠ t₁ → (k : ℝ) * W ≤ φ (c k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hc0, hφ0]
      simp
    | succ k ih =>
      intro hk
      have hk' : c k ≠ t₁ := by
        intro h
        exact hk (by rw [hcS, h, Lemma5_4Aux.nextCut_self])
      rcases Lemma5_4Aux.nextCut_spec φ W t₁ (c k) with h | h
      · exact absurd ((hcS k).trans h) hk
      · rw [hcS]
        have h1 := ih hk'
        have e : ((k : ℝ) + 1) * W = k * W + W := by ring
        push_cast
        linarith
  -- so there are at most `1 + s_*/T` pieces
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊s / W⌋₊ := ⟨_, rfl⟩
  have hNW : (N : ℝ) * W ≤ s := by
    have h1 : (N : ℝ) ≤ s / W := by
      rw [hN]
      exact Nat.floor_le (div_nonneg hs0 hW0)
    exact (le_div_iff₀ hW).1 h1
  have hcN : c (N + 1) = t₁ := by
    by_contra hne
    have h1 := hcnt (N + 1) hne
    have h2 := hφs (c (N + 1)) (hcI (N + 1)).2
    have h3 : s / W < (N : ℝ) + 1 := by
      rw [hN]
      exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hW] at h3
    push_cast at h1
    linarith
  -- each piece has first changes of mass at most `T + 4w`, hence activity at most `9T`
  have hpiece : ∀ k, T.act (c k) (c (k + 1)) ≤ 9 * W := by
    intro k
    have hck := hcI k
    have hck1 := hcI (k + 1)
    rcases eq_or_lt_of_le (hcmono k) with heq | hlt
    · rw [← heq, Lemma5_4Aux.act_self]
      linarith
    · have hlt' : (c k).val < (c (k + 1)).val := Fin.lt_def.1 hlt
      have hlt'' := (c (k + 1)).isLt
      obtain ⟨d', hd'⟩ : ∃ d' : Fin n, d'.val + 1 = (c (k + 1)).val :=
        ⟨⟨(c (k + 1)).val - 1, by omega⟩,
          by show (c (k + 1)).val - 1 + 1 = (c (k + 1)).val; omega⟩
      have hcd' : c k ≤ d' := Fin.le_def.2 (by omega)
      have hd'd : d' < c (k + 1) := Fin.lt_def.2 (by omega)
      -- first changes before the last step of the piece: less than `T`
      have hfirst : φ d' < φ (c k) + W :=
        Lemma5_4Aux.lt_nextCut φ W t₁ hcd' (by rw [← hcS k]; exact hd'd) (hd'd.le.trans hck1.2)
      -- the last step: activity at most `4w`
      have hstep : T.act d' (c (k + 1)) ≤ 4 * w :=
        Lemma5_4Aux.act_step_le T hv hrank (hck.1.trans hcd') hd'd.le hck1.2 (by omega)
      have hadd : T.act t₀ (c (k + 1)) ≤ T.act t₀ d' + T.act d' (c (k + 1)) :=
        Lemma5_4Aux.act_le_add T hv (hck.1.trans hcd') hd'd.le
      -- the claim
      have hclaim : T.act (c k) (c (k + 1)) ≤
          T.act t₀ (c (k + 1)) - T.act t₀ (c k) + 4 * w :=
        Lemma5_4Aux.act_le_first T hv hrank hck.1 (hcmono k) hck1.2
      linarith [hφ d', hφ (c k)]
  -- the sub-intervals inside a piece
  obtain ⟨Inn, hInn⟩ : ∃ Inn : Fin l → Prop,
      ∀ j, Inn j ↔ ∃ k, k < N + 1 ∧ c k ≤ I.t₀ j ∧ I.t₁ j ≤ c (k + 1) :=
    ⟨_, fun _ => Iff.rfl⟩
  -- a sub-interval inside no piece straddles one of the cuts `c 1, …, c N`
  have hstr : ∀ j, ¬ Inn j → ∃ k, 1 ≤ k ∧ k ≤ N ∧ I.t₀ j < c k ∧ c k < I.t₁ j := by
    intro j hj
    have hj0 := (hin j).1
    have hj1 := (hin j).2
    obtain ⟨m, hmP, hmN, hmG⟩ : ∃ m, c m ≤ I.t₀ j ∧ m ≤ N ∧
        ∀ k, m < k → k ≤ N → ¬ c k ≤ I.t₀ j :=
      ⟨Nat.findGreatest (fun k => c k ≤ I.t₀ j) N,
        Nat.findGreatest_spec (P := fun k => c k ≤ I.t₀ j) (Nat.zero_le N)
          (show c 0 ≤ I.t₀ j by rw [hc0]; exact hj0),
        Nat.findGreatest_le N,
        fun k h1 h2 => Nat.findGreatest_is_greatest (P := fun k => c k ≤ I.t₀ j) h1 h2⟩
    have hb : c (m + 1) < I.t₁ j := by
      by_contra hb
      push_neg at hb
      exact hj ((hInn j).2 ⟨m, by omega, hmP, hb⟩)
    have hm1 : m + 1 ≤ N := by
      by_contra hm1
      have hmN' : m = N := by omega
      rw [hmN', hcN] at hb
      exact absurd hj1 (not_le.2 hb)
    exact ⟨m + 1, by omega, hm1, not_le.1 (hmG (m + 1) (by omega) hm1), hb⟩
  choose! κ hκ1 hκN hκa hκb using hstr
  -- (2.1) within each piece
  have hclamp : ∀ k, ∑ j, T.act ((Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₀ j)
      ((Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₁ j) ^ q ≤ C0 * (9 * W) ^ q := by
    intro k
    calc _ ≤ C0 * T.act (c k) (c (k + 1)) ^ q :=
          h4 T hv hrat hrank _ (Lemma5_4Aux.inside_clampI I (hcmono k))
      _ ≤ C0 * (9 * W) ^ q := by
          apply mul_le_mul_of_nonneg_left _ hC0.le
          exact Real.rpow_le_rpow (Lemma5_4Aux.act_nonneg T hv _ _) (hpiece k) (by linarith)
  have hsplit : ∀ j, T.act (I.t₀ j) (I.t₁ j) ^ q ≤ (if Inn j then 0 else W ^ q) +
      ∑ k ∈ range (N + 1), T.act ((Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₀ j)
        ((Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₁ j) ^ q := by
    intro j
    have hnn : ∀ k ∈ range (N + 1), 0 ≤ T.act ((Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₀ j)
        ((Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₁ j) ^ q :=
      fun k _ => Real.rpow_nonneg (Lemma5_4Aux.act_nonneg T hv _ _) _
    split_ifs with hc
    · rw [zero_add]
      obtain ⟨k, hkN, hk0, hk1⟩ := (hInn j).1 hc
      have e0 : (Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₀ j = I.t₀ j := by
        show max _ (min _ _) = _
        rw [min_eq_right ((I.le j).trans hk1), max_eq_right hk0]
      have e1 : (Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₁ j = I.t₁ j := by
        show max _ (min _ _) = _
        rw [min_eq_right hk1, max_eq_right (hk0.trans (I.le j))]
      calc T.act (I.t₀ j) (I.t₁ j) ^ q
          = T.act ((Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₀ j)
              ((Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₁ j) ^ q := by rw [e0, e1]
        _ ≤ _ := single_le_sum hnn (mem_range.2 hkN)
    · -- a straddling sub-interval contributes at most `u^q ≤ T^q`
      exact le_add_of_le_of_nonneg (Real.rpow_le_rpow (hJ0 j) (hJW j) (by linarith))
        (sum_nonneg hnn)
  -- at most one sub-interval straddles each cut
  have hcross : ((univ.filter (fun j => ¬ Inn j)).card : ℝ) ≤ N := by
    have hc : (univ.filter (fun j => ¬ Inn j)).card ≤ (Icc 1 N).card := by
      apply card_le_card_of_injOn κ
      · intro j hj
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
        simp only [coe_Icc, Set.mem_Icc]
        exact ⟨hκ1 j hj, hκN j hj⟩
      · intro j hj j' hj' heq
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have h1 := I.disj j j' h
          have h2 := hκb j hj
          have h3 := hκa j' hj'
          rw [← heq] at h3
          exact lt_irrefl _ ((h2.trans_le h1).trans h3)
        · have h1 := I.disj j' j h
          have h2 := hκb j' hj'
          have h3 := hκa j hj
          rw [heq] at h3
          exact lt_irrefl _ ((h2.trans_le h1).trans h3)
    simp only [Nat.card_Icc, add_tsub_cancel_right] at hc
    exact_mod_cast hc
  have hcard_sum : ∑ j, (if Inn j then (0:ℝ) else W ^ q) =
      ((univ.filter (fun j => ¬ Inn j)).card : ℝ) * W ^ q := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have hWq : W ^ q = W * W ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [Real.rpow_add hW, Real.rpow_one]
  have h9W : (9 * W) ^ q = 9 ^ q * W ^ q := Real.mul_rpow (by norm_num) hW0
  have hX : 0 ≤ W ^ (q - 1) := Real.rpow_nonneg hW0 _
  have hN1W : ((N : ℝ) + 1) * W ≤ 2 * s := by nlinarith
  have hY : 0 ≤ C0 * 9 ^ q * W ^ (q - 1) := by positivity
  calc ∑ j, T.act (I.t₀ j) (I.t₁ j) ^ q
      ≤ ∑ j, ((if Inn j then 0 else W ^ q) +
          ∑ k ∈ range (N + 1), T.act ((Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₀ j)
            ((Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₁ j) ^ q) := sum_le_sum fun j _ => hsplit j
    _ = ∑ j, (if Inn j then 0 else W ^ q) +
          ∑ k ∈ range (N + 1), ∑ j, T.act ((Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₀ j)
            ((Lemma5_4Aux.clampI I (c k) (c (k + 1))).t₁ j) ^ q := by
        rw [sum_add_distrib]
        congr 1
        exact sum_comm
    _ ≤ (N : ℝ) * W ^ q + ∑ k ∈ range (N + 1), C0 * (9 * W) ^ q := by
        rw [hcard_sum]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hcross (Real.rpow_nonneg hW0 _)
        · exact sum_le_sum fun k _ => hclamp k
    _ = (N : ℝ) * W ^ q + ((N : ℝ) + 1) * (C0 * (9 * W) ^ q) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (1 + 2 * C0 * 9 ^ q) * s * W ^ (q - 1) := by
        rw [h9W, hWq]
        have f1 := mul_le_mul_of_nonneg_right hNW hX
        have f2 := mul_le_mul_of_nonneg_right hN1W hY
        nlinarith [f1, f2]

end Halving
