module

public import Mathlib

/-!
# Proposition 3.1: the greedy choice of intervals

Auxiliary lemmas for the covering argument in the proof of Proposition 3.1 (`Prop3_1/Covering.lean`,
(3.14)): from the last good position satisfying (3.13) take `[i-B, i)`, discard the good positions in
it, and repeat on the earlier ones (`prop3_1_greedy`); the increments of a nondecreasing function over
the chosen intervals (`prop3_1_telescope`); (3.13) at a position (`Sat_eq3_13`).
-/

@[expose] public section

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

/-- (3.13) at position `i`. -/
def Sat_eq3_13 (f : ℕ → ℝ) (good : ℕ → Prop) [DecidablePred good] (B : ℕ) (C14 cstar : ℝ)
    (i : ℕ) : Prop :=
  B ≤ i ∧ (B : ℝ) - C14 - 10 * Real.logb 2 B + cstar * ((Ico (i - B) i).filter good).card ≤
    f i - f (i - B)

end Halving
