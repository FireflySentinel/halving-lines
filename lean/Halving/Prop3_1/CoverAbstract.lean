import Mathlib

/-!
# Proposition 3.1: the covering argument inside one segment

Abstract form of the covering argument in the proof of Proposition 3.1 (cf. (3.4), (3.14)).  Positions `i < n` of a segment (physical dyadic depths), grouped
into `K` consecutive time units `[st u, st (u+1))`.  Good positions are ordinary and form units
by themselves.  `info i` is the actual angular information at position `i`, `f i` the information
`f_i(j)` of §3.3 (nondecreasing in `i`).

Greedy choice: from the last good position satisfying (3.13) take `[i-B, i)`, discard the good
positions in it, repeat on the earlier ones.  With `J` blocks one gets (3.14) and the bound for `a_l` of the form (3.4).
-/

namespace Halving

open Finset

/-! ### Auxiliary lemmas for the covering argument -/

/-- The greedy choice: from the last element i of S below m take it as an endpoint, discard
the elements of S in [i - B, i), and repeat below i - B. -/
theorem prop3_1_greedy (S : Finset ℕ) (B : ℕ) (hSB : ∀ s ∈ S, B ≤ s) (m : ℕ) :
    ∃ E : Finset ℕ, E ⊆ S ∧ (∀ a ∈ E, a < m) ∧
      (∀ a ∈ E, ∀ b ∈ E, a < b → a + B ≤ b) ∧
      (∀ s ∈ S, s < m → s ∈ E ∨ ∃ a ∈ E, a - B ≤ s ∧ s < a) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hne : (S.filter (· < m)).Nonempty
    · obtain ⟨i, hiS, himax⟩ : ∃ i, i ∈ S.filter (· < m) ∧ ∀ s ∈ S.filter (· < m), s ≤ i :=
        ⟨_, Finset.max'_mem _ hne, fun s hs => Finset.le_max' _ s hs⟩
      rw [Finset.mem_filter] at hiS
      have hBi : B ≤ i := hSB i hiS.1
      obtain ⟨E', hE'S, hE'lt, hE'sep, hE'cov⟩ := ih (i - B) (by omega)
      refine ⟨insert i E', Finset.insert_subset hiS.1 hE'S, ?_, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.1 ha with h | h
        · rw [h]; exact hiS.2
        · have := hE'lt a h; omega
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with h | h <;> rcases Finset.mem_insert.1 hb with h' | h'
        · omega
        · have := hE'lt b h'; omega
        · have := hE'lt a h; omega
        · exact hE'sep a h b h' hab
      · intro s hs hsm
        have hsi : s ≤ i := himax s (Finset.mem_filter.2 ⟨hs, hsm⟩)
        by_cases h1 : s = i
        · left; rw [h1]; exact Finset.mem_insert_self _ _
        by_cases h2 : i - B ≤ s
        · right; exact ⟨i, Finset.mem_insert_self _ _, h2, by omega⟩
        · rcases hE'cov s hs (by omega) with h | ⟨a, ha, h⟩
          · left; exact Finset.mem_insert_of_mem h
          · right; exact ⟨a, Finset.mem_insert_of_mem ha, h⟩
    · refine ⟨∅, Finset.empty_subset _, by simp, by simp, ?_⟩
      intro s hs hsm
      exact absurd ⟨s, Finset.mem_filter.2 ⟨hs, hsm⟩⟩ hne

/-- Increments of a monotone function over separated intervals [a - B, a]. -/
theorem prop3_1_telescope (f : ℕ → ℝ) (n B : ℕ) (hf : ∀ i i', i ≤ i' → i' ≤ n → f i ≤ f i')
    (E : Finset ℕ) : ∀ m, m ≤ n → (∀ a ∈ E, B ≤ a ∧ a ≤ m) →
      (∀ a ∈ E, ∀ b ∈ E, a < b → a + B ≤ b) →
      ∑ a ∈ E, (f a - f (a - B)) ≤ f m - f 0 := by
  induction E using Finset.induction_on_max with
  | empty =>
    intro m hm _ _
    rw [Finset.sum_empty, sub_nonneg]
    exact hf 0 m (Nat.zero_le _) hm
  | insert a s ha ih =>
    intro m hm hE hsep
    rw [Finset.sum_insert (fun h => lt_irrefl a (ha a h))]
    have haE := hE a (Finset.mem_insert_self _ _)
    have h1 : ∑ x ∈ s, (f x - f (x - B)) ≤ f (a - B) - f 0 := by
      apply ih (a - B) (by omega)
      · intro x hx
        refine ⟨(hE x (Finset.mem_insert_of_mem hx)).1, ?_⟩
        have := hsep x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self _ _) (ha x hx)
        omega
      · intro x hx y hy h
        exact hsep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) h
    have h2 : f a ≤ f m := hf a m haE.2 hm
    linarith

/-- Every position below st K lies in a unit. -/
theorem prop3_1_exists_unit (st : ℕ → ℕ) (hst0 : st 0 = 0) (K x : ℕ) (hx : x < st K) :
    ∃ u, u < K ∧ st u ≤ x ∧ x < st (u + 1) := by
  classical
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, hst0] at hx; omega
    · exact h
  have hP : ∃ u, x < st (u + 1) := ⟨K - 1, by rwa [Nat.sub_add_cancel hK]⟩
  refine ⟨Nat.find hP, ?_, ?_, Nat.find_spec hP⟩
  · have := Nat.find_min' hP (show x < st (K - 1 + 1) by rwa [Nat.sub_add_cancel hK])
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hP) with h | h
    · rw [h, hst0]; exact Nat.zero_le _
    · obtain ⟨w, hw⟩ : ∃ w, Nat.find hP = w + 1 := ⟨Nat.find hP - 1, by omega⟩
      have := Nat.find_min hP (show w < Nat.find hP by omega)
      rw [hw]
      exact not_lt.1 this

/-- A position t lies in the windows [st u, st (u + Q)) of at most Q units u. -/
theorem prop3_1_card_window (st : ℕ → ℕ) (hst : StrictMono st) (t Q K : ℕ) :
    ((range K).filter (fun u => st u ≤ t ∧ t < st (u + Q))).card ≤ Q := by
  rcases ((range K).filter (fun u => st u ≤ t ∧ t < st (u + Q))).eq_empty_or_nonempty with hW | hW
  · rw [hW]; simp
  · obtain ⟨m, hmW, hmin⟩ : ∃ m ∈ (range K).filter (fun u => st u ≤ t ∧ t < st (u + Q)),
        ∀ u ∈ (range K).filter (fun u => st u ≤ t ∧ t < st (u + Q)), m ≤ u :=
      ⟨_, Finset.min'_mem _ hW, fun u hu => Finset.min'_le _ u hu⟩
    have hsub : (range K).filter (fun u => st u ≤ t ∧ t < st (u + Q)) ⊆ Ico m (m + Q) := by
      intro u hu
      have hm' := (Finset.mem_filter.1 hmW).2
      have hu' := (Finset.mem_filter.1 hu).2
      refine Finset.mem_Ico.2 ⟨hmin u hu, ?_⟩
      by_contra h
      have : st (m + Q) ≤ st u := hst.monotone (not_lt.1 h)
      omega
    calc _ ≤ (Ico m (m + Q)).card := Finset.card_le_card hsub
      _ = Q := by simp

/-- Sum of a nonnegative function over a finite union. -/
theorem prop3_1_sum_biUnion_le (s : Finset ℕ) (t : ℕ → Finset ℕ) (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ a ∈ s, ∑ x ∈ t a, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h : ∑ x ∈ t a ∪ s.biUnion t, g x + ∑ x ∈ t a ∩ s.biUnion t, g x =
        ∑ x ∈ t a, g x + ∑ x ∈ s.biUnion t, g x := Finset.sum_union_inter
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, g x := Finset.sum_nonneg (fun x _ => hg x)
    linarith

/-- (3.13) at position `i`. -/
def Sat_eq3_13 (f : ℕ → ℝ) (good : ℕ → Prop) [DecidablePred good] (B : ℕ) (C14 cstar : ℝ)
    (i : ℕ) : Prop :=
  B ≤ i ∧ (B : ℝ) - C14 - 10 * Real.logb 2 B + cstar * ((Ico (i - B) i).filter good).card ≤
    f i - f (i - B)

open Classical in
/-- **The covering argument of Proposition 3.1 (cf. (3.4), (3.14)).** -/
theorem prop3_1_cover (K n B Q : ℕ) (st : ℕ → ℕ) (hst : StrictMono st) (hst0 : st 0 = 0)
    (hstK : st K = n) (good ord : ℕ → Prop) [DecidablePred good] [DecidablePred ord]
    (hgo : ∀ i, good i → ord i)
    (hgunit : ∀ i, i < n → good i → ∃ u, u < K ∧ st u = i ∧ st (u + 1) = i + 1)
    (info f : ℕ → ℝ) (hinfo : ∀ i, 0 ≤ info i)
    (hf : ∀ i i', i ≤ i' → i' ≤ n → f i ≤ f i')
    (e e' ε₄ g₁ C14 Clam cstar : ℝ) (hcstar : 0 ≤ cstar) (hClam : 0 ≤ Clam)
    -- non-ordinary information (proof of Proposition 4.5)
    (h2a : ∑ i ∈ (range n).filter (fun i => ¬ ord i), info i ≤ e * K)
    (h2b : ∀ u, u < K → ∑ i ∈ (Ico (st u) (st (u + 1))).filter ord, info i ≤ Clam)
    -- look-ahead requirement (proof of Proposition 4.5)
    (h3 : (((range (K - Q)).filter fun u => ∀ v ∈ Ico u (u + Q), ¬ good (st v)).card : ℝ) ≤
      e' * K)
    -- (4.4)
    (h4 : ∀ P : Finset ℕ, (∀ p ∈ P, p + B ≤ n) →
      (∀ p ∈ P, ∀ p' ∈ P, p < p' → p + B ≤ p') →
      ∑ p ∈ P, ∑ i ∈ (Ico p (p + B)).filter ord, info i ≤
        P.card * ((B : ℝ) + 4 * Real.logb 2 B) + e * K)
    -- good-position requirement of Proposition 4.5
    (h1 : g₁ * K ≤ (((range n).filter good).card : ℝ))
    -- (3.13) holds at all but ε₄ K good positions
    (h47 : ((((range n).filter fun i => good i ∧ ¬ Sat_eq3_13 f good B C14 cstar i).card : ℕ) : ℝ) ≤
      ε₄ * K) :
    ∃ J : ℕ,
      (J : ℝ) * ((B : ℝ) - C14 - 10 * Real.logb 2 B) ≤ f n - f 0 ∧
      (J : ℝ) * ((B : ℝ) - C14 - 10 * Real.logb 2 B) + cstar * (g₁ * K - ε₄ * K - J) ≤
        f n - f 0 ∧
      ∑ i ∈ range n, info i ≤
        J * ((B : ℝ) + 4 * Real.logb 2 B) + 2 * e * K +
          Clam * (e' * K + Q + (Q + 1) * (ε₄ * K + J) + Q * J) := by
  -- good positions satisfying (3.13)
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ,
      S = (range n).filter (fun i => good i ∧ Sat_eq3_13 f good B C14 cstar i) := ⟨_, rfl⟩
  have hmemS : ∀ i, i ∈ S ↔ i < n ∧ good i ∧ Sat_eq3_13 f good B C14 cstar i := by
    intro i; rw [hS, Finset.mem_filter, Finset.mem_range]
  have hSsat : ∀ s ∈ S, B ≤ s ∧ (B : ℝ) - C14 - 10 * Real.logb 2 B +
      cstar * (((Ico (s - B) s).filter good).card : ℝ) ≤ f s - f (s - B) :=
    fun s hs => ((hmemS s).1 hs).2.2
  have hSB : ∀ s ∈ S, B ≤ s := fun s hs => (hSsat s hs).1
  -- the greedy endpoints
  obtain ⟨E, hES, -, hsep, hcov⟩ := prop3_1_greedy S B hSB n
  have hEn : ∀ a ∈ E, a < n := fun a ha => ((hmemS a).1 (hES ha)).1
  have hEB : ∀ a ∈ E, B ≤ a := fun a ha => hSB a (hES ha)
  -- good positions violating (3.13)
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset ℕ,
      Bad = (range n).filter (fun i => good i ∧ ¬ Sat_eq3_13 f good B C14 cstar i) := ⟨_, rfl⟩
  have hmemBad : ∀ i, i ∈ Bad ↔ i < n ∧ good i ∧ ¬ Sat_eq3_13 f good B C14 cstar i := by
    intro i; rw [hBad, Finset.mem_filter, Finset.mem_range]
  have hBadK : (Bad.card : ℝ) ≤ ε₄ * K := by rw [hBad]; exact h47
  have hε : 0 ≤ ε₄ * K := le_trans (Nat.cast_nonneg _) hBadK
  have hgoodS : g₁ * K - ε₄ * K ≤ (S.card : ℝ) := by
    have hsub : (range n).filter good ⊆ S ∪ Bad := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      by_cases h : Sat_eq3_13 f good B C14 cstar i
      · exact Finset.mem_union_left _ ((hmemS i).2 ⟨hi.1, hi.2, h⟩)
      · exact Finset.mem_union_right _ ((hmemBad i).2 ⟨hi.1, hi.2, h⟩)
    have h' : (((range n).filter good).card : ℝ) ≤ S.card + Bad.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith
  -- covered good positions
  have hSE : ((S \ E).card : ℝ) ≤ ∑ a ∈ E, (((Ico (a - B) a).filter good).card : ℝ) := by
    have hsub : S \ E ⊆ E.biUnion (fun a => (Ico (a - B) a).filter good) := by
      intro s hs
      rw [Finset.mem_sdiff] at hs
      rcases hcov s hs.1 ((hmemS s).1 hs.1).1 with h | ⟨a, ha, h1, h2⟩
      · exact absurd h hs.2
      · exact Finset.mem_biUnion.2
          ⟨a, ha, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, ((hmemS s).1 hs.1).2.1⟩⟩
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast this
  have hSEcard : (S.card : ℝ) = (S \ E).card + E.card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hES).symm
  -- (3.13) summed over the chosen intervals
  have hsumD : ∑ a ∈ E, ((B : ℝ) - C14 - 10 * Real.logb 2 B +
      cstar * (((Ico (a - B) a).filter good).card : ℝ)) ≤ ∑ a ∈ E, (f a - f (a - B)) :=
    Finset.sum_le_sum (fun a ha => (hSsat a (hES ha)).2)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsumD
  have htel : ∑ a ∈ E, (f a - f (a - B)) ≤ f n - f 0 :=
    prop3_1_telescope f n B hf E n le_rfl (fun a ha => ⟨hEB a ha, (hEn a ha).le⟩) hsep
  have hcnn : 0 ≤ cstar * ∑ a ∈ E, (((Ico (a - B) a).filter good).card : ℝ) :=
    mul_nonneg hcstar (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  refine ⟨E.card, ?_, ?_, ?_⟩
  · linarith
  · have hle : cstar * (g₁ * K - ε₄ * K - E.card) ≤
        cstar * ∑ a ∈ E, (((Ico (a - B) a).filter good).card : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hcstar
      linarith
    linarith
  -- the information bound for `a_l` (cf. (3.4))
  obtain ⟨cov, hcovdef⟩ : ∃ cov : ℕ → Prop, cov = fun x => ∃ a ∈ E, a - B ≤ x ∧ x < a :=
    ⟨_, rfl⟩
  have hcov_iff : ∀ x, cov x ↔ ∃ a ∈ E, a - B ≤ x ∧ x < a := by
    intro x; subst hcovdef; exact Iff.rfl
  -- covered ordinary positions: (4.4)
  have hcovsum : ∑ i ∈ ((range n).filter ord).filter cov, info i ≤
      ∑ a ∈ E, ∑ i ∈ (Ico (a - B) a).filter ord, info i := by
    have hsub : ((range n).filter ord).filter cov ⊆
        E.biUnion (fun a => (Ico (a - B) a).filter ord) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_filter] at hx
      obtain ⟨a, ha, h1, h2⟩ := (hcov_iff x).1 hx.2
      exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, hx.1.2⟩⟩
    calc _ ≤ ∑ i ∈ E.biUnion (fun a => (Ico (a - B) a).filter ord), info i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hinfo i)
      _ ≤ _ := prop3_1_sum_biUnion_le E _ info hinfo
  have hinj : Set.InjOn (fun a => a - B) (E : Set ℕ) := by
    intro a ha b hb hab
    have h1 := hEB a ha
    have h2 := hEB b hb
    simp only at hab
    omega
  have hcovbd : ∑ a ∈ E, ∑ i ∈ (Ico (a - B) a).filter ord, info i ≤
      E.card * ((B : ℝ) + 4 * Real.logb 2 B) + e * K := by
    have hP := h4 (E.image (fun a => a - B)) ?_ ?_
    · have heq : ∑ p ∈ E.image (fun a => a - B), ∑ i ∈ (Ico p (p + B)).filter ord, info i =
          ∑ a ∈ E, ∑ i ∈ (Ico (a - B) a).filter ord, info i := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        simp only [Nat.sub_add_cancel (hEB x hx)]
      have hcard : ((E.image (fun a => a - B)).card : ℝ) = E.card := by
        rw [Finset.card_image_of_injOn hinj]
      rw [heq, hcard] at hP
      exact hP
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      have := hEB x hx
      have := hEn x hx
      omega
    · intro p hp p' hp' hlt
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp'
      have := hEB x hx
      have := hEB y hy
      have := hsep x hx y hy (by omega)
      omega
  -- uncovered ordinary positions: units carrying them
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ,
      U = (range K).filter (fun u => ∃ x, st u ≤ x ∧ x < st (u + 1) ∧ ord x ∧ ¬ cov x) :=
    ⟨_, rfl⟩
  have hmemU : ∀ u, u ∈ U ↔ u < K ∧ ∃ x, st u ≤ x ∧ x < st (u + 1) ∧ ord x ∧ ¬ cov x := by
    intro u; rw [hU, Finset.mem_filter, Finset.mem_range]
  have huncsum : ∑ i ∈ ((range n).filter ord).filter (fun i => ¬ cov i), info i ≤
      U.card * Clam := by
    have hsub : ((range n).filter ord).filter (fun i => ¬ cov i) ⊆
        U.biUnion (fun u => (Ico (st u) (st (u + 1))).filter ord) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨u, huK, hu1, hu2⟩ := prop3_1_exists_unit st hst0 K x (by rw [hstK]; exact hx.1.1)
      exact Finset.mem_biUnion.2 ⟨u, (hmemU u).2 ⟨huK, x, hu1, hu2, hx.1.2, hx.2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hu1, hu2⟩, hx.1.2⟩⟩
    calc _ ≤ ∑ i ∈ U.biUnion (fun u => (Ico (st u) (st (u + 1))).filter ord), info i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hinfo i)
      _ ≤ ∑ u ∈ U, ∑ i ∈ (Ico (st u) (st (u + 1))).filter ord, info i :=
          prop3_1_sum_biUnion_le U _ info hinfo
      _ ≤ ∑ u ∈ U, Clam := Finset.sum_le_sum (fun u hu => h2b u ((hmemU u).1 hu).1)
      _ = U.card * Clam := by rw [Finset.sum_const, nsmul_eq_mul]
  -- uncovered good positions
  obtain ⟨Gu, hGu⟩ : ∃ Gu : Finset ℕ, Gu = (range n).filter (fun x => good x ∧ ¬ cov x) :=
    ⟨_, rfl⟩
  have hmemGu : ∀ x, x ∈ Gu ↔ x < n ∧ good x ∧ ¬ cov x := by
    intro x; rw [hGu, Finset.mem_filter, Finset.mem_range]
  have hGucard : (Gu.card : ℝ) ≤ ε₄ * K + E.card := by
    have hsub : Gu ⊆ Bad ∪ E := by
      intro x hx
      obtain ⟨hxn, hxg, hxc⟩ := (hmemGu x).1 hx
      by_cases hs : Sat_eq3_13 f good B C14 cstar x
      · apply Finset.mem_union_right
        rcases hcov x ((hmemS x).2 ⟨hxn, hxg, hs⟩) hxn with h | h
        · exact h
        · exact absurd ((hcov_iff x).2 h) hxc
      · exact Finset.mem_union_left _ ((hmemBad x).2 ⟨hxn, hxg, hs⟩)
    have : (Gu.card : ℝ) ≤ Bad.card + E.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = Gu ∪ E.image (fun a => a - B) := ⟨_, rfl⟩
  have hTcard : (T.card : ℝ) ≤ ε₄ * K + 2 * E.card := by
    have h1 : T.card ≤ Gu.card + (E.image (fun a => a - B)).card := by
      rw [hT]; exact Finset.card_union_le _ _
    have h2 : (E.image (fun a => a - B)).card ≤ E.card := Finset.card_image_le
    have : (T.card : ℝ) ≤ Gu.card + E.card := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    linarith
  obtain ⟨U2, hU2⟩ : ∃ U2 : Finset ℕ,
      U2 = (range (K - Q)).filter fun u => ∀ v ∈ Ico u (u + Q), ¬ good (st v) := ⟨_, rfl⟩
  have hU2card : (U2.card : ℝ) ≤ e' * K := by rw [hU2]; exact h3
  obtain ⟨U3, hU3⟩ : ∃ U3 : Finset ℕ,
      U3 = T.biUnion (fun t => (range K).filter (fun u => st u ≤ t ∧ t < st (u + Q))) :=
    ⟨_, rfl⟩
  have hUsub : U ⊆ (Ico (K - Q) K ∪ U2) ∪ U3 := by
    intro u hu
    obtain ⟨huK, x, hx1, hx2, hxo, hxc⟩ := (hmemU u).1 hu
    by_cases hu1 : K - Q ≤ u
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Ico.2 ⟨hu1, huK⟩))
    by_cases hu2 : ∀ v ∈ Ico u (u + Q), ¬ good (st v)
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [hU2, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hu2⟩
    push Not at hu2
    obtain ⟨v, hv, hvg⟩ := hu2
    rw [Finset.mem_Ico] at hv
    apply Finset.mem_union_right
    rw [hU3, Finset.mem_biUnion]
    have hvK : v < K := by omega
    have htn : st v < n := by rw [← hstK]; exact hst hvK
    have hstuv : st u ≤ st v := hst.monotone hv.1
    have hstvQ : st v < st (u + Q) := hst hv.2
    have hxt : x ≤ st v := by
      rcases Nat.eq_or_lt_of_le hv.1 with h | h
      · obtain ⟨w, -, hw1, hw2⟩ := hgunit (st v) htn hvg
        have hwv : w = v := hst.injective hw1
        rw [hwv] at hw2
        have : st (u + 1) = st (v + 1) := by rw [h]
        omega
      · have : st (u + 1) ≤ st v := hst.monotone h
        omega
    by_cases hct : cov (st v)
    · obtain ⟨a, ha, ha1, ha2⟩ := (hcov_iff _).1 hct
      have hxne : x ≠ st v := by
        intro hxe
        rw [hxe] at hxc
        exact hxc hct
      have hxa : x < a - B := by
        by_contra hcon
        push Not at hcon
        exact hxc ((hcov_iff x).2 ⟨a, ha, hcon, by omega⟩)
      refine ⟨a - B, ?_, ?_⟩
      · rw [hT]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨huK, by omega, by omega⟩
    · refine ⟨st v, ?_, ?_⟩
      · rw [hT]; exact Finset.mem_union_left _ ((hmemGu _).2 ⟨htn, hvg, hct⟩)
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨huK, hstuv, hstvQ⟩
  have hUcard : (U.card : ℝ) ≤ Q + e' * K + Q * (ε₄ * K + 2 * E.card) := by
    have hc : U.card ≤ (Ico (K - Q) K).card + U2.card + U3.card :=
      (Finset.card_le_card hUsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hc1 : (Ico (K - Q) K).card ≤ Q := by simp; omega
    have hc3 : U3.card ≤ T.card * Q := by
      rw [hU3]
      exact Finset.card_biUnion_le_card_mul _ _ _ (fun t _ => prop3_1_card_window st hst t Q K)
    have hc' : (U.card : ℝ) ≤ (Ico (K - Q) K).card + U2.card + U3.card := by exact_mod_cast hc
    have hc1' : ((Ico (K - Q) K).card : ℝ) ≤ Q := by exact_mod_cast hc1
    have hc3' : (U3.card : ℝ) ≤ T.card * Q := by exact_mod_cast hc3
    have hTQ : (T.card : ℝ) * Q ≤ (ε₄ * K + 2 * E.card) * Q :=
      mul_le_mul_of_nonneg_right hTcard (Nat.cast_nonneg Q)
    linarith
  have hU' : (U.card : ℝ) ≤ e' * K + Q + (Q + 1) * (ε₄ * K + E.card) + Q * E.card := by
    have hJ : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
    linarith
  have hClamU : (U.card : ℝ) * Clam ≤
      Clam * (e' * K + Q + (Q + 1) * (ε₄ * K + E.card) + Q * E.card) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hU' hClam
  have hsplitA := Finset.sum_filter_add_sum_filter_not (range n) ord info
  have hsplitB := Finset.sum_filter_add_sum_filter_not ((range n).filter ord) cov info
  linarith

end Halving
