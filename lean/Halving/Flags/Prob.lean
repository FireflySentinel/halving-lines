module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Field

/-!
# §2.1, (2.5): elementary probability comparisons

All logarithms are to base 2.
-/

@[expose] public section

namespace Halving.Flags

open Finset

/-- (2.5), first half: `𝔼 log(p_i/q_i) ≥ 0` when `∑ q_i ≤ 1`. -/
theorem gibbs {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hp1 : ∑ i ∈ s, p i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) (hqp : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hq1 : ∑ i ∈ s, q i ≤ 1) :
    0 ≤ ∑ i ∈ s, p i * Real.logb 2 (p i / q i) := by
  have key : ∀ i ∈ s, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i hi
    rcases (hp i hi).eq_or_lt with h0 | hpos
    · rw [← h0]
      simpa using hq0 i hi
    · have hqpos := hqp i hi hpos
      have h := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
      have e1 : Real.log (p i / q i) = -Real.log (q i / p i) := by
        rw [← Real.log_inv, inv_div]
      have e2 : p i * (q i / p i - 1) = q i - p i := by
        field_simp
      have h2 := mul_le_mul_of_nonneg_left h hpos.le
      rw [e1]
      linarith
  have hsum : 0 ≤ ∑ i ∈ s, p i * Real.log (p i / q i) := by
    have h3 := Finset.sum_le_sum key
    rw [Finset.sum_sub_distrib, hp1] at h3
    linarith
  have e3 : ∑ i ∈ s, p i * Real.logb 2 (p i / q i)
      = (∑ i ∈ s, p i * Real.log (p i / q i)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.logb]
    ring
  rw [e3]
  exact div_nonneg hsum (Real.log_pos (by norm_num)).le

/-- (2.5), second half: `ℙ{log(q_i/p_i) > t} ≤ 2^{-t}`. -/
theorem tail_le {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∑ i ∈ s, q i ≤ 1) (t : ℝ) :
    ∑ i ∈ s with (0 < p i ∧ 0 < q i ∧ t < Real.logb 2 (q i / p i)), p i ≤ (2 : ℝ) ^ (-t) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) _
  have hpt : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) _
  have hstep : ∀ i, (i ∈ s ∧ (0 < p i ∧ 0 < q i ∧ t < Real.logb 2 (q i / p i))) →
      p i ≤ q i * (2 : ℝ) ^ (-t) := by
    intro i hi
    obtain ⟨_, hpi, hqi, ht⟩ := hi
    have h1 : (2 : ℝ) ^ t < q i / p i :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) (div_pos hqi hpi)).1 ht
    rw [lt_div_iff₀ hpi] at h1
    rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ hpt]
    linarith
  calc ∑ i ∈ s with (0 < p i ∧ 0 < q i ∧ t < Real.logb 2 (q i / p i)), p i
      ≤ ∑ i ∈ s with (0 < p i ∧ 0 < q i ∧ t < Real.logb 2 (q i / p i)),
          q i * (2 : ℝ) ^ (-t) := Finset.sum_le_sum fun i hi => hstep i (Finset.mem_filter.1 hi)
    _ = (∑ i ∈ s with (0 < p i ∧ 0 < q i ∧ t < Real.logb 2 (q i / p i)), q i) * (2 : ℝ) ^ (-t) := by
        rw [Finset.sum_mul]
    _ ≤ 1 * (2 : ℝ) ^ (-t) := by
        apply mul_le_mul_of_nonneg_right _ hpos.le
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i hi _ => hq0 i hi)).trans hq1
    _ = (2 : ℝ) ^ (-t) := one_mul _

theorem ofFn_congr_aux {α : Type*} {k : ℕ} (u v : Fin k → α) (h : ∀ j, u j = v j) :
    List.ofFn u = List.ofFn v := by
  rw [funext h]

theorem snoc_castLE {α : Type*} {n : ℕ} (f' : Fin n → α) (a : α) {k : ℕ} (hk : k ≤ n)
    (h' : k ≤ n + 1) (j : Fin k) :
    (Fin.snoc (α := fun _ => α) f' a : Fin (n + 1) → α) (Fin.castLE h' j) =
      f' (Fin.castLE hk j) := by
  have e : Fin.castLE h' j = Fin.castSucc (Fin.castLE hk j) := Fin.ext rfl
  rw [e, Fin.snoc_castSucc]

/-- Weights chosen step by step (each depending on the prefix already chosen), each summing to at
most one, multiply to weights summing to at most one. -/
theorem sum_prod_le_one {α : Type*} [Fintype α] (w : List α → α → ℝ) (hw0 : ∀ l a, 0 ≤ w l a)
    (hw1 : ∀ l, ∑ a, w l a ≤ 1) (n : ℕ) :
    ∑ f : Fin n → α, ∏ i : Fin n,
        w (List.ofFn fun j : Fin i => f (Fin.castLE (le_of_lt i.isLt) j)) (f i) ≤ 1 := by
  obtain ⟨W, hW⟩ : ∃ W : ∀ m : ℕ, (Fin m → α) → ℝ, ∀ m f, W m f =
      ∏ i : Fin m, w (List.ofFn fun j : Fin i => f (Fin.castLE (le_of_lt i.isLt) j)) (f i) :=
    ⟨_, fun _ _ => rfl⟩
  have hW0 : ∀ m f, 0 ≤ W m f := fun m f => by
    rw [hW]
    exact Finset.prod_nonneg fun i _ => hw0 _ _
  have hconv : ∀ m, ∑ f : Fin m → α, ∏ i : Fin m,
        w (List.ofFn fun j : Fin i => f (Fin.castLE (le_of_lt i.isLt) j)) (f i)
      = ∑ f : Fin m → α, W m f := fun m =>
    Finset.sum_congr rfl fun f _ => (hW m f).symm
  rw [hconv]
  induction n with
  | zero =>
    have h0 : ∀ f : Fin 0 → α, W 0 f = 1 := fun f => by simp [hW]
    simp [h0]
  | succ n ih =>
    have hstep : ∀ (f' : Fin n → α) (a : α),
        W (n + 1) (Fin.snoc (α := fun _ => α) f' a) = W n f' * w (List.ofFn f') a := by
      intro f' a
      rw [hW, hW, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.snoc_castSucc]
        refine congrArg (fun l => w l (f' i)) (ofFn_congr_aux _ _ ?_)
        intro j
        exact snoc_castLE f' a (le_of_lt i.isLt) _ j
      · rw [Fin.snoc_last]
        refine congrArg (fun l => w l a) (ofFn_congr_aux _ _ ?_)
        intro j
        exact snoc_castLE f' a (le_refl n) _ j
    calc ∑ f : Fin (n + 1) → α, W (n + 1) f
        = ∑ p : α × (Fin n → α),
            W (n + 1) ((Fin.snocEquiv fun _ : Fin (n + 1) => α) p) :=
          (Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (n + 1) => α) (W (n + 1))).symm
      _ = ∑ f' : Fin n → α, ∑ a : α, W (n + 1) (Fin.snoc (α := fun _ => α) f' a) := by
          rw [Fintype.sum_prod_type_right]
          rfl
      _ = ∑ f' : Fin n → α, W n f' * ∑ a, w (List.ofFn f') a := by
          refine Finset.sum_congr rfl fun f' _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => hstep f' a
      _ ≤ ∑ f' : Fin n → α, W n f' * 1 :=
          Finset.sum_le_sum fun f' _ => mul_le_mul_of_nonneg_left (hw1 _) (hW0 _ _)
      _ = ∑ f' : Fin n → α, W n f' := by simp
      _ ≤ 1 := ih

/-- Fibre lemma: if S is a union of fibres of g, each of which is good, then S is good. -/
theorem fibre_le {Ω β : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq β] (P : Ω → ℝ)
    (g : Ω → β) (E : Finset Ω) (t : ℝ) (S : Finset Ω)
    (hS : ∀ ω ∈ S, t * ∑ ω' ∈ univ.filter (fun ω' => g ω' = g ω), P ω' ≤
          ∑ ω' ∈ (univ.filter (fun ω' => g ω' = g ω)) ∩ E, P ω')
    (hsat : ∀ ω ∈ S, ∀ ω', g ω' = g ω → ω' ∈ S) :
    t * ∑ ω ∈ S, P ω ≤ ∑ ω ∈ S ∩ E, P ω := by
  have h1 : ∑ ω ∈ S, P ω = ∑ b ∈ S.image g, ∑ ω ∈ S with g ω = b, P ω :=
    (Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem g hω) P).symm
  have h2 : ∑ ω ∈ S ∩ E, P ω = ∑ b ∈ S.image g, ∑ ω ∈ (S ∩ E) with g ω = b, P ω :=
    (Finset.sum_fiberwise_of_maps_to
      (fun ω hω => Finset.mem_image_of_mem g (Finset.mem_inter.1 hω).1) P).symm
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  obtain ⟨ω0, hω0, rfl⟩ := Finset.mem_image.1 hb
  have e1 : S.filter (fun ω => g ω = g ω0) = univ.filter (fun ω' => g ω' = g ω0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hsat ω0 hω0 x h, h⟩⟩
  have e2 : (S ∩ E).filter (fun ω => g ω = g ω0) = (univ.filter (fun ω' => g ω' = g ω0)) ∩ E := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hE⟩, h⟩
      exact ⟨h, hE⟩
    · rintro ⟨h, hE⟩
      exact ⟨⟨hsat ω0 hω0 x h, hE⟩, h⟩
  rw [e1, e2]
  exact hS ω0 hω0

/-- The maximal inequality for nested partitions: the probability that the conditional average
of `E` over the cell containing the sample reaches `t` at some level `j ≤ n` is at most
`ℙ(E)/t`.  Level `j` cells are the fibres of `g j`; `g (j+1)` refines `g j`. -/
theorem maximal_ineq {Ω β : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq β] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (n : ℕ) (g : ℕ → Ω → β) (hnest : ∀ j ω ω', g (j + 1) ω = g (j + 1) ω' → g j ω = g j ω')
    (E : Finset Ω) (t : ℝ) (ht : 0 < t) :
    ∑ ω ∈ univ.filter (fun ω => ∃ j ≤ n,
        t * ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), P ω' ≤
          ∑ ω' ∈ (univ.filter (fun ω' => g j ω' = g j ω)) ∩ E, P ω'), P ω
      ≤ (∑ ω ∈ E, P ω) / t := by
  classical
  obtain ⟨Good, hGood⟩ : ∃ Good : ℕ → Ω → Prop, ∀ j ω, Good j ω ↔
      (t * ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), P ω' ≤
        ∑ ω' ∈ (univ.filter (fun ω' => g j ω' = g j ω)) ∩ E, P ω') :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hnest' : ∀ k j, k ≤ j → ∀ ω ω', g j ω = g j ω' → g k ω = g k ω' := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact fun ω ω' h => h
    | succ j hkj ih => exact fun ω ω' h => ih ω ω' (hnest j ω ω' h)
  have hcell : ∀ j ω ω', g j ω' = g j ω → (Good j ω' ↔ Good j ω) := by
    intro j ω ω' h
    simp only [hGood, h]
  have hgoodk : ∀ k j, k ≤ j → ∀ ω ω', g j ω' = g j ω → (Good k ω' ↔ Good k ω) :=
    fun k j hkj ω ω' h => hcell k ω ω' (hnest' k j hkj ω' ω h)
  have fib : ∀ (j : ℕ) (S : Finset Ω), (∀ ω ∈ S, Good j ω) →
      (∀ ω ∈ S, ∀ ω', g j ω' = g j ω → ω' ∈ S) →
      t * ∑ ω ∈ S, P ω ≤ ∑ ω ∈ S ∩ E, P ω :=
    fun j S hS hsat => fibre_le P (g j) E t S (fun ω hω => (hGood j ω).1 (hS ω hω)) hsat
  have key : ∀ m, t * ∑ ω ∈ univ.filter (fun ω => ∃ j ≤ m, Good j ω), P ω ≤
      ∑ ω ∈ (univ.filter (fun ω => ∃ j ≤ m, Good j ω)) ∩ E, P ω := by
    intro m
    induction m with
    | zero =>
      apply fib 0
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        obtain ⟨j, hj, hg⟩ := hω
        have hj0 : j = 0 := by omega
        subst hj0
        exact hg
      · intro ω hω ω' h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        obtain ⟨j, hj, hg⟩ := hω
        have hj0 : j = 0 := by omega
        subst hj0
        exact ⟨0, le_refl 0, (hcell 0 ω ω' h).2 hg⟩
    | succ m ih =>
      obtain ⟨B, hB⟩ : ∃ B : Finset Ω, ∀ ω, ω ∈ B ↔ ∃ j ≤ m, Good j ω :=
        ⟨univ.filter (fun ω => ∃ j ≤ m, Good j ω), fun ω => by simp⟩
      obtain ⟨H, hH⟩ : ∃ H : Finset Ω, ∀ ω, ω ∈ H ↔ Good (m + 1) ω ∧ ¬ ∃ j ≤ m, Good j ω :=
        ⟨univ.filter (fun ω => Good (m + 1) ω ∧ ¬ ∃ j ≤ m, Good j ω), fun ω => by simp⟩
      have eB : univ.filter (fun ω => ∃ j ≤ m, Good j ω) = B := by
        ext ω
        simp [hB]
      rw [eB] at ih
      have hunion : univ.filter (fun ω => ∃ j ≤ m + 1, Good j ω) = B ∪ H := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hB, hH]
        constructor
        · rintro ⟨j, hj, hg⟩
          by_cases h : ∃ j ≤ m, Good j ω
          · exact Or.inl h
          · right
            have hjm : j = m + 1 := by
              by_contra hne
              exact h ⟨j, by omega, hg⟩
            subst hjm
            exact ⟨hg, h⟩
        · rintro (⟨j, hj, hg⟩ | ⟨hg, _⟩)
          · exact ⟨j, by omega, hg⟩
          · exact ⟨m + 1, le_refl _, hg⟩
      have hdisj : Disjoint B H := by
        rw [Finset.disjoint_left]
        intro ω h1 h2
        exact ((hH ω).1 h2).2 ((hB ω).1 h1)
      have hdisj' : Disjoint (B ∩ E) (H ∩ E) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left hdisj)
      have hfibH : t * ∑ ω ∈ H, P ω ≤ ∑ ω ∈ H ∩ E, P ω := by
        apply fib (m + 1)
        · intro ω hω
          exact ((hH ω).1 hω).1
        · intro ω hω ω' h
          rw [hH] at hω ⊢
          refine ⟨(hcell (m + 1) ω ω' h).2 hω.1, ?_⟩
          rintro ⟨j, hj, hg⟩
          exact hω.2 ⟨j, hj, (hgoodk j (m + 1) (by omega) ω ω' h).1 hg⟩
      rw [hunion, Finset.sum_union hdisj, Finset.union_inter_distrib_right,
        Finset.sum_union hdisj', mul_add]
      exact add_le_add ih hfibH
  have hsub : ∑ ω ∈ (univ.filter (fun ω => ∃ j ≤ n, Good j ω)) ∩ E, P ω ≤ ∑ ω ∈ E, P ω :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun ω _ _ => hP ω)
  have hfin := key n
  have hF : ∀ F : Finset Ω, (∀ ω, ω ∈ F ↔ ∃ j ≤ n, Good j ω) →
      ∑ ω ∈ F, P ω ≤ (∑ ω ∈ E, P ω) / t := by
    intro F hFmem
    have eF : F = univ.filter (fun ω => ∃ j ≤ n, Good j ω) := by
      ext ω
      simp [hFmem]
    rw [eF, le_div_iff₀ ht]
    linarith
  apply hF
  intro ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hGood]

/-- Weighted fibre lemma: if S is a union of fibres of g, on each of which the `Q`-mass is at least
`t` times the `P`-mass, then the same holds on S. -/
theorem fibre_le_gen {Ω β : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq β] (P Q : Ω → ℝ)
    (g : Ω → β) (t : ℝ) (S : Finset Ω)
    (hS : ∀ ω ∈ S, t * ∑ ω' ∈ univ.filter (fun ω' => g ω' = g ω), P ω' ≤
          ∑ ω' ∈ univ.filter (fun ω' => g ω' = g ω), Q ω')
    (hsat : ∀ ω ∈ S, ∀ ω', g ω' = g ω → ω' ∈ S) :
    t * ∑ ω ∈ S, P ω ≤ ∑ ω ∈ S, Q ω := by
  have h1 : ∑ ω ∈ S, P ω = ∑ b ∈ S.image g, ∑ ω ∈ S with g ω = b, P ω :=
    (Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem g hω) P).symm
  have h2 : ∑ ω ∈ S, Q ω = ∑ b ∈ S.image g, ∑ ω ∈ S with g ω = b, Q ω :=
    (Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem g hω) Q).symm
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  obtain ⟨ω0, hω0, rfl⟩ := Finset.mem_image.1 hb
  have e1 : S.filter (fun ω => g ω = g ω0) = univ.filter (fun ω' => g ω' = g ω0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hsat ω0 hω0 x h, h⟩⟩
  rw [e1]
  exact hS ω0 hω0

/-- Weighted maximal inequality at finite depth `n` (Doob-type, for a nonnegative weight `Q`). -/
theorem maximal_ineq_gen {Ω β : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq β]
    (P Q : Ω → ℝ) (hQ : ∀ ω, 0 ≤ Q ω)
    (n : ℕ) (g : ℕ → Ω → β) (hnest : ∀ j ω ω', g (j + 1) ω = g (j + 1) ω' → g j ω = g j ω')
    (t : ℝ) (ht : 0 < t) :
    ∑ ω ∈ univ.filter (fun ω => ∃ j ≤ n,
        t * ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), P ω' ≤
          ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), Q ω'), P ω
      ≤ (∑ ω, Q ω) / t := by
  classical
  obtain ⟨Good, hGood⟩ : ∃ Good : ℕ → Ω → Prop, ∀ j ω, Good j ω ↔
      (t * ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), P ω' ≤
        ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), Q ω') :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hnest' : ∀ k j, k ≤ j → ∀ ω ω', g j ω = g j ω' → g k ω = g k ω' := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact fun ω ω' h => h
    | succ j hkj ih => exact fun ω ω' h => ih ω ω' (hnest j ω ω' h)
  have hcell : ∀ j ω ω', g j ω' = g j ω → (Good j ω' ↔ Good j ω) := by
    intro j ω ω' h
    simp only [hGood, h]
  have hgoodk : ∀ k j, k ≤ j → ∀ ω ω', g j ω' = g j ω → (Good k ω' ↔ Good k ω) :=
    fun k j hkj ω ω' h => hcell k ω ω' (hnest' k j hkj ω' ω h)
  have fib : ∀ (j : ℕ) (S : Finset Ω), (∀ ω ∈ S, Good j ω) →
      (∀ ω ∈ S, ∀ ω', g j ω' = g j ω → ω' ∈ S) →
      t * ∑ ω ∈ S, P ω ≤ ∑ ω ∈ S, Q ω :=
    fun j S hS hsat => fibre_le_gen P Q (g j) t S (fun ω hω => (hGood j ω).1 (hS ω hω)) hsat
  have key : ∀ m, t * ∑ ω ∈ univ.filter (fun ω => ∃ j ≤ m, Good j ω), P ω ≤
      ∑ ω ∈ univ.filter (fun ω => ∃ j ≤ m, Good j ω), Q ω := by
    intro m
    induction m with
    | zero =>
      apply fib 0
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        obtain ⟨j, hj, hg⟩ := hω
        have hj0 : j = 0 := by omega
        subst hj0
        exact hg
      · intro ω hω ω' h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        obtain ⟨j, hj, hg⟩ := hω
        have hj0 : j = 0 := by omega
        subst hj0
        exact ⟨0, le_refl 0, (hcell 0 ω ω' h).2 hg⟩
    | succ m ih =>
      obtain ⟨B, hB⟩ : ∃ B : Finset Ω, ∀ ω, ω ∈ B ↔ ∃ j ≤ m, Good j ω :=
        ⟨univ.filter (fun ω => ∃ j ≤ m, Good j ω), fun ω => by simp⟩
      obtain ⟨H, hH⟩ : ∃ H : Finset Ω, ∀ ω, ω ∈ H ↔ Good (m + 1) ω ∧ ¬ ∃ j ≤ m, Good j ω :=
        ⟨univ.filter (fun ω => Good (m + 1) ω ∧ ¬ ∃ j ≤ m, Good j ω), fun ω => by simp⟩
      have eB : univ.filter (fun ω => ∃ j ≤ m, Good j ω) = B := by
        ext ω
        simp [hB]
      rw [eB] at ih
      have hunion : univ.filter (fun ω => ∃ j ≤ m + 1, Good j ω) = B ∪ H := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hB, hH]
        constructor
        · rintro ⟨j, hj, hg⟩
          by_cases h : ∃ j ≤ m, Good j ω
          · exact Or.inl h
          · right
            have hjm : j = m + 1 := by
              by_contra hne
              exact h ⟨j, by omega, hg⟩
            subst hjm
            exact ⟨hg, h⟩
        · rintro (⟨j, hj, hg⟩ | ⟨hg, _⟩)
          · exact ⟨j, by omega, hg⟩
          · exact ⟨m + 1, le_refl _, hg⟩
      have hdisj : Disjoint B H := by
        rw [Finset.disjoint_left]
        intro ω h1 h2
        exact ((hH ω).1 h2).2 ((hB ω).1 h1)
      have hfibH : t * ∑ ω ∈ H, P ω ≤ ∑ ω ∈ H, Q ω := by
        apply fib (m + 1)
        · intro ω hω
          exact ((hH ω).1 hω).1
        · intro ω hω ω' h
          rw [hH] at hω ⊢
          refine ⟨(hcell (m + 1) ω ω' h).2 hω.1, ?_⟩
          rintro ⟨j, hj, hg⟩
          exact hω.2 ⟨j, hj, (hgoodk j (m + 1) (by omega) ω ω' h).1 hg⟩
      rw [hunion, Finset.sum_union hdisj, Finset.sum_union hdisj, mul_add]
      exact add_le_add ih hfibH
  have hsub : ∑ ω ∈ univ.filter (fun ω => ∃ j ≤ n, Good j ω), Q ω ≤ ∑ ω, Q ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun ω _ _ => hQ ω)
  have hfin := key n
  have hF : ∀ F : Finset Ω, (∀ ω, ω ∈ F ↔ ∃ j ≤ n, Good j ω) →
      ∑ ω ∈ F, P ω ≤ (∑ ω, Q ω) / t := by
    intro F hFmem
    have eF : F = univ.filter (fun ω => ∃ j ≤ n, Good j ω) := by
      ext ω
      simp [hFmem]
    rw [eF, le_div_iff₀ ht]
    linarith
  apply hF
  intro ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hGood]

open Classical in
/-- (2.5), last assertion of Lemma 2.5 (`lem:gibbs`): for a nested sequence of finite
partitions (level `j` cells are the fibres of `g j`; `g (j+1)` refines `g j`), `f ≥ 0` and `t > 0`,
the probability that the conditional average of `f` over the cell of the sample reaches `t` at
some level is at most `𝔼 f / t`. -/
theorem maximal_ineq_avg {Ω β : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq β] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (g : ℕ → Ω → β)
    (hnest : ∀ j ω ω', g (j + 1) ω = g (j + 1) ω' → g j ω = g j ω') (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) (t : ℝ) (ht : 0 < t) :
    ∑ ω ∈ univ.filter (fun ω => ∃ j, t * ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), P ω' ≤
        ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), P ω' * f ω'), P ω
      ≤ (∑ ω, P ω * f ω) / t := by
  obtain ⟨Good, hGood⟩ : ∃ Good : ℕ → Ω → Prop, ∀ j ω, Good j ω ↔
      (t * ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), P ω' ≤
        ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), P ω' * f ω') :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hex : ∀ ω, ∃ N : ℕ, (∃ j, Good j ω) → ∃ j ≤ N, Good j ω := by
    intro ω
    by_cases h : ∃ j, Good j ω
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, fun _ => ⟨j, le_refl j, hj⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose N hN using hex
  have hM : ∀ ω, (∃ j, Good j ω) → ∃ j ≤ univ.sup N, Good j ω := by
    intro ω h
    obtain ⟨j, hj, hg⟩ := hN ω h
    exact ⟨j, hj.trans (Finset.le_sup (Finset.mem_univ ω)), hg⟩
  have hsub : univ.filter (fun ω => ∃ j, t * ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), P ω' ≤
        ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), P ω' * f ω') ⊆
      univ.filter (fun ω => ∃ j ≤ univ.sup N,
        t * ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), P ω' ≤
          ∑ ω' ∈ univ.filter (fun ω' => g j ω' = g j ω), P ω' * f ω') := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hGood] at hω ⊢
    exact hM ω hω
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hP ω)).trans
    (maximal_ineq_gen P (fun ω => P ω * f ω) (fun ω => mul_nonneg (hP ω) (hf ω))
      (univ.sup N) g hnest t ht)

end Halving.Flags
