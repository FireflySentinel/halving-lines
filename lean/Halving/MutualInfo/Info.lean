module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Field

/-!
# §6.3, Lemma 3.3: information on a finite measure space

All quantities are pointwise: a finite set `Ω` of flags carries nonnegative weights `μ`
(not necessarily normalised, so that restricting `μ` to an event is again such a weight).
A random variable is any function on `Ω`; `cell μ W ω` is the mass of the atom of `W`
containing `ω`.  Information is measured in bits.

* `condEnt μ X Y` is `H(X | Y)`, `cmi μ A Y Z` is `I(A ; Y | Z)`;
* `klCond μ A Y Z ω` is `D_KL(L(A | Y, Z) ‖ L(A | Z))` at the atom of `ω`;
* `condExp μ G F ω` is `E[F | G]` at the atom of `ω`.

Main facts: the elementary probability comparison (2.5) (`gibbs`, `tail_bound`),
`cmi = H(A|Z) - H(A|Y,Z) ≥ 0`, monotonicity of conditional entropy under refinement,
`E[klCond] = cmi` (the averaged conditional law against the coarser one gives the conditional
mutual information), nonnegativity of `klCond`, the tower property of `condExp`, and the bound
`H(X | Y) ≤ log₂ N` when `X` has at most `N` values in each atom of `Y`.
-/

@[expose] public section

namespace Halving.MutualInfo

open Finset Real

variable {Ω : Type*} [Fintype Ω]

section Defs

variable (μ : Ω → ℝ)

/-- The pair of two random variables. -/
def pr {α β : Type*} (X : Ω → α) (Y : Ω → β) : Ω → α × β := fun ω => (X ω, Y ω)

/-- Mass of the event `W = b`. -/
noncomputable def mass {β : Type*} [DecidableEq β] (W : Ω → β) (b : β) : ℝ :=
  ∑ ω, if W ω = b then μ ω else 0

/-- Mass of the atom of `W` containing `ω`. -/
noncomputable def cell {β : Type*} [DecidableEq β] (W : Ω → β) (ω : Ω) : ℝ := mass μ W (W ω)

/-- `V` is a function of `W`. -/
def Determines {β γ : Type*} (W : Ω → β) (V : Ω → γ) : Prop :=
  ∀ ω ω', W ω = W ω' → V ω = V ω'

/-- Conditional entropy `H(X | Y)` in bits. -/
noncomputable def condEnt {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β) : ℝ :=
  ∑ ω, μ ω * logb 2 (cell μ Y ω / cell μ (pr X Y) ω)

/-- Conditional mutual information `I(A ; Y | Z)` in bits. -/
noncomputable def cmi {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  ∑ ω, μ ω * logb 2 (cell μ (pr A (pr Y Z)) ω * cell μ Z ω /
    (cell μ (pr A Z) ω * cell μ (pr Y Z) ω))

/-- `P(A = a | Y)` at the atom of `ω`. -/
noncomputable def condProb {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Ω → α) (Y : Ω → β) (a : α) (ω : Ω) : ℝ :=
  mass μ (pr A Y) (a, Y ω) / cell μ Y ω

/-- `D_KL(L(A | Y, Z) ‖ L(A | Z))` at the atom of `ω`, in bits. -/
noncomputable def klCond {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Ω → α) (Y : Ω → β) (Z : Ω → γ) (ω : Ω) : ℝ :=
  ∑ a ∈ univ.image A, condProb μ A (pr Y Z) a ω *
    logb 2 (condProb μ A (pr Y Z) a ω / condProb μ A Z a ω)

/-- `E[F | G]` at the atom of `ω`. -/
noncomputable def condExp {β : Type*} [DecidableEq β] (G : Ω → β) (F : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ ω', if G ω' = G ω then μ ω' * F ω' else 0) / cell μ G ω

end Defs

variable {μ : Ω → ℝ}
variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

section Mass

theorem mass_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (W : Ω → β) (b : β) : 0 ≤ mass μ W b :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [hμ ω]

theorem cell_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (W : Ω → β) (ω : Ω) : 0 ≤ cell μ W ω :=
  mass_nonneg hμ W _

theorem le_cell (hμ : ∀ ω, 0 ≤ μ ω) (W : Ω → β) (ω : Ω) : μ ω ≤ cell μ W ω := by
  have h := Finset.single_le_sum (f := fun ω' => if W ω' = W ω then μ ω' else 0)
    (fun ω' _ => by split_ifs <;> simp [hμ ω']) (Finset.mem_univ ω)
  simpa [cell, mass] using h

theorem cell_pos (hμ : ∀ ω, 0 ≤ μ ω) (W : Ω → β) {ω : Ω} (h : 0 < μ ω) : 0 < cell μ W ω :=
  lt_of_lt_of_le h (le_cell hμ W ω)

theorem mass_le_mass (hμ : ∀ ω, 0 ≤ μ ω) (W : Ω → β) (V : Ω → γ) (b : β) (c : γ)
    (h : ∀ ω, W ω = b → V ω = c) : mass μ W b ≤ mass μ V c := by
  unfold mass
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hw : W ω = b
  · simp [hw, h ω hw]
  · simp only [hw, if_false]; split_ifs <;> simp [hμ ω]

theorem cell_le_cell (hμ : ∀ ω, 0 ≤ μ ω) {W : Ω → β} {V : Ω → γ} (h : Determines W V)
    (ω : Ω) : cell μ W ω ≤ cell μ V ω :=
  mass_le_mass hμ W V _ _ fun ω' hω' => h ω' ω hω'

theorem cell_congr {W : Ω → β} {V : Ω → γ} (h₁ : Determines W V) (h₂ : Determines V W) :
    cell μ W = cell μ V := by
  funext ω
  unfold cell mass
  refine Finset.sum_congr rfl fun ω' _ => ?_
  have : W ω' = W ω ↔ V ω' = V ω := ⟨h₁ ω' ω, h₂ ω' ω⟩
  simp only [this]

theorem mass_eq_zero (hμ : ∀ ω, 0 ≤ μ ω) {W : Ω → β} {b : β} (h : mass μ W b = 0) :
    ∀ ω, W ω = b → μ ω = 0 := by
  intro ω hω
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ => by
    split_ifs <;> simp [hμ ω'])).1 h ω (Finset.mem_univ ω)
  simpa [hω] using h'

/-- Grouping a sum by the values of `W`. -/
theorem sum_mul_comp (W : Ω → β) (t : Finset β) (ht : ∀ ω, W ω ∈ t) (F : β → ℝ) :
    ∑ ω, μ ω * F (W ω) = ∑ b ∈ t, mass μ W b * F b := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := t) (g := W) (fun ω _ => ht ω)]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold mass
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with h
  · rw [h]
  · simp

theorem sum_mass (W : Ω → β) (t : Finset β) (ht : ∀ ω, W ω ∈ t) :
    ∑ b ∈ t, mass μ W b = ∑ ω, μ ω := by
  have := sum_mul_comp (μ := μ) W t ht (fun _ => 1)
  simpa using this.symm

theorem sum_mass_pr_fst (A : Ω → α) (Z : Ω → γ) (z : γ) :
    ∑ a ∈ univ.image A, mass μ (pr A Z) (a, z) = mass μ Z z := by
  unfold mass pr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hz : Z ω = z
  · simp only [hz, Prod.mk.injEq, and_true]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hz]

theorem mul_div_self_le {m x : ℝ} (hx : 0 ≤ x) : m * (x / m) ≤ x := by
  rcases eq_or_ne m 0 with h | h
  · simp [h, hx]
  · rw [mul_div_cancel₀ _ h]

end Mass

section Gibbs

/-- The elementary comparison (2.5), first part, in the form used throughout:
`∑ μ (1 - q/p) ≤ ∑ μ log(p/q)` when `p, q > 0` wherever `μ > 0`. -/
theorem gibbs (hμ : ∀ ω, 0 ≤ μ ω) (p q : Ω → ℝ) (hp : ∀ ω, 0 < μ ω → 0 < p ω)
    (hq : ∀ ω, 0 < μ ω → 0 < q ω) :
    ∑ ω, μ ω * (1 - q ω / p ω) ≤ ∑ ω, μ ω * log (p ω / q ω) := by
  refine Finset.sum_le_sum fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h | h
  · simp [← h]
  · have h1 := log_le_sub_one_of_pos (div_pos (hq ω h) (hp ω h))
    have h2 : log (p ω / q ω) = - log (q ω / p ω) := by rw [← log_inv, inv_div]
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (hμ ω)

/-- The tail form of (2.5): the mass where `Q(W) > 2^x · P(W)` is at most `2^{-x} ∑ Q`. -/
theorem tail_bound (hμ : ∀ ω, 0 ≤ μ ω) (W : Ω → β) (t : Finset β) (ht : ∀ ω, W ω ∈ t)
    (Q : β → ℝ) (hQ : ∀ b, 0 ≤ Q b) (x : ℝ) :
    ∑ ω, (if (2:ℝ) ^ x * cell μ W ω < Q (W ω) then μ ω else 0) ≤
      (2:ℝ) ^ (-x) * ∑ b ∈ t, Q b := by
  set F : β → ℝ := fun b => if (2:ℝ) ^ x * mass μ W b < Q b then (1:ℝ) else 0 with hF
  have h1 : ∑ ω, (if (2:ℝ) ^ x * cell μ W ω < Q (W ω) then μ ω else 0) =
      ∑ b ∈ t, mass μ W b * F b := by
    rw [← sum_mul_comp W t ht F]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : (2:ℝ) ^ x * mass μ W (W ω) < Q (W ω) <;> simp [hF, cell, h]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hinv : (2:ℝ) ^ (-x) * 2 ^ x = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  simp only [hF]
  split_ifs with h
  · have : mass μ W b = (2:ℝ) ^ (-x) * (2 ^ x * mass μ W b) := by
      rw [← mul_assoc, hinv, one_mul]
    rw [mul_one, this]
    exact mul_le_mul_of_nonneg_left h.le (Real.rpow_nonneg (by norm_num) _)
  · simp only [mul_zero]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hQ b)

/-- The tail form of (2.5) with the information written as a logarithm (`x ≥ 0`). -/
theorem tail_bound_logb (hμ : ∀ ω, 0 ≤ μ ω) (W : Ω → β) (t : Finset β) (ht : ∀ ω, W ω ∈ t)
    (Q : β → ℝ) (hQ : ∀ b, 0 ≤ Q b) {x : ℝ} (hx : 0 ≤ x) :
    ∑ ω, (if x < logb 2 (Q (W ω) / cell μ W ω) then μ ω else 0) ≤
      (2:ℝ) ^ (-x) * ∑ b ∈ t, Q b := by
  refine le_trans (Finset.sum_le_sum fun ω _ => ?_) (tail_bound hμ W t ht Q hQ x)
  by_cases hlt : x < logb 2 (Q (W ω) / cell μ W ω)
  · rw [if_pos hlt]
    rcases (hμ ω).eq_or_lt with h0 | h0
    · rw [← h0]; split_ifs <;> simp
    · have hc := cell_pos hμ W h0
      have hy : 0 < Q (W ω) / cell μ W ω := by
        rcases (div_nonneg (hQ (W ω)) hc.le).eq_or_lt with h | h
        · rw [← h] at hlt; simp at hlt; linarith
        · exact h
      have := (Real.lt_logb_iff_rpow_lt (by norm_num) hy).1 hlt
      rw [if_pos ((lt_div_iff₀ hc).1 this)]
  · rw [if_neg hlt]; split_ifs <;> simp [hμ ω]

end Gibbs

section Entropy

theorem logb_combine {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    logb 2 (a * b / (c * d)) = logb 2 (b / c) - logb 2 (d / a) := by
  unfold logb
  rw [log_div (mul_pos ha hb).ne' (mul_pos hc hd).ne', log_mul ha.ne' hb.ne',
    log_mul hc.ne' hd.ne', log_div hb.ne' hc.ne', log_div hd.ne' ha.ne']
  ring

theorem determines_pr_snd (X : Ω → α) (Y : Ω → β) : Determines (pr X Y) Y :=
  fun _ _ h => (Prod.mk.inj h).2

theorem determines_pr_fst (X : Ω → α) (Y : Ω → β) : Determines (pr X Y) X :=
  fun _ _ h => (Prod.mk.inj h).1

/-- `I(A;Y|Z) = H(A|Z) - H(A|Y,Z)`. -/
theorem cmi_eq_sub (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi μ A Y Z = condEnt μ A Z - condEnt μ A (pr Y Z) := by
  unfold cmi condEnt
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h | h
  · simp [← h]
  · rw [logb_combine (cell_pos hμ _ h) (cell_pos hμ _ h) (cell_pos hμ _ h) (cell_pos hμ _ h)]
    ring

/-- Conditional mutual information is nonnegative. -/
theorem cmi_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    0 ≤ cmi μ A Y Z := by
  set W := pr A (pr Y Z) with hWdef
  set p : Ω → ℝ := fun ω => cell μ W ω with hpdef
  set q : Ω → ℝ := fun ω => cell μ (pr A Z) ω * cell μ (pr Y Z) ω / cell μ Z ω with hqdef
  have hp : ∀ ω, 0 < μ ω → 0 < p ω := fun ω h => cell_pos hμ _ h
  have hq : ∀ ω, 0 < μ ω → 0 < q ω := fun ω h =>
    div_pos (mul_pos (cell_pos hμ _ h) (cell_pos hμ _ h)) (cell_pos hμ _ h)
  have hg := gibbs hμ p q hp hq
  set Qf : α × (β × γ) → ℝ := fun w =>
    mass μ (pr A Z) (w.1, w.2.2) * mass μ (pr Y Z) w.2 / mass μ Z w.2.2 with hQfdef
  have hQf : ∀ w, 0 ≤ Qf w := fun w =>
    div_nonneg (mul_nonneg (mass_nonneg hμ _ _) (mass_nonneg hμ _ _)) (mass_nonneg hμ _ _)
  have hsum : ∑ ω, μ ω * (q ω / p ω) ≤ ∑ ω, μ ω := by
    have ht : ∀ ω, W ω ∈ (univ.image A) ×ˢ (univ.image (pr Y Z)) := fun ω =>
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ω),
        Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩
    set F : α × (β × γ) → ℝ := fun w => Qf w / mass μ W w with hF
    have h1 : ∑ ω, μ ω * (q ω / p ω) = ∑ ω, μ ω * F (W ω) := rfl
    rw [h1, sum_mul_comp W _ ht F]
    calc ∑ w ∈ (univ.image A) ×ˢ (univ.image (pr Y Z)), mass μ W w * (Qf w / mass μ W w)
        ≤ ∑ w ∈ (univ.image A) ×ˢ (univ.image (pr Y Z)), Qf w :=
          Finset.sum_le_sum fun w _ => mul_div_self_le (hQf w)
      _ = ∑ v ∈ univ.image (pr Y Z), (∑ a ∈ univ.image A, mass μ (pr A Z) (a, v.2)) *
            (mass μ (pr Y Z) v / mass μ Z v.2) := by
          rw [Finset.sum_product, Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Qf]; ring
      _ ≤ ∑ v ∈ univ.image (pr Y Z), mass μ (pr Y Z) v := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [sum_mass_pr_fst]
          exact mul_div_self_le (mass_nonneg hμ _ _)
      _ = ∑ ω, μ ω := sum_mass _ _ (fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ ω))
  have hcmi : cmi μ A Y Z = (∑ ω, μ ω * log (p ω / q ω)) / log 2 := by
    unfold cmi
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [p, q, logb]
    rw [div_div_eq_mul_div]
    ring
  rw [hcmi]
  apply div_nonneg _ (log_nonneg (by norm_num))
  have : ∑ ω, μ ω * (1 - q ω / p ω) = ∑ ω, μ ω - ∑ ω, μ ω * (q ω / p ω) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ω _ => ?_; ring
  linarith

/-- Conditioning on more reduces entropy. -/
theorem condEnt_pr_le (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEnt μ A (pr Y Z) ≤ condEnt μ A Z := by
  have := cmi_nonneg hμ A Y Z
  rw [cmi_eq_sub hμ] at this
  linarith

theorem condEnt_congr {X : Ω → α} {Y : Ω → β} {Y' : Ω → γ} (h₁ : Determines Y Y')
    (h₂ : Determines Y' Y) : condEnt μ X Y = condEnt μ X Y' := by
  unfold condEnt
  rw [cell_congr h₁ h₂, cell_congr (W := pr X Y) (V := pr X Y')
    (fun ω ω' h => by
      simp only [pr, Prod.mk.injEq] at h ⊢; exact ⟨h.1, h₁ ω ω' h.2⟩)
    (fun ω ω' h => by
      simp only [pr, Prod.mk.injEq] at h ⊢; exact ⟨h.1, h₂ ω ω' h.2⟩)]

/-- Conditional entropy decreases under refinement of the conditioning partition. -/
theorem condEnt_anti (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α) {V' : Ω → β} {V : Ω → γ}
    (h : Determines V' V) : condEnt μ X V' ≤ condEnt μ X V := by
  rw [condEnt_congr (μ := μ) (X := X) (Y := V') (Y' := pr V' V)
    (fun ω ω' hh => by simp only [pr, Prod.mk.injEq]; exact ⟨hh, h ω ω' hh⟩)
    (determines_pr_fst V' V)]
  exact condEnt_pr_le hμ X V' V

theorem condEnt_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α) (Y : Ω → β) : 0 ≤ condEnt μ X Y := by
  refine Finset.sum_nonneg fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h | h
  · simp [← h]
  · refine mul_nonneg (hμ ω) (logb_nonneg (by norm_num) ?_)
    rw [le_div_iff₀ (cell_pos hμ _ h), one_mul]
    exact cell_le_cell hμ (determines_pr_snd X Y) ω

/-- `H(X | Y) ≤ log₂ N · (total mass)` when, inside each atom of `Y`, `X` is determined by a
label `B` taking at most `N` values. -/
theorem condEnt_le_logb_card (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α) (Y : Ω → β) (B : Ω → δ)
    (S : Finset δ) (hB : ∀ ω, B ω ∈ S) (hXB : Determines (pr B Y) X) :
    condEnt μ X Y ≤ logb 2 S.card * ∑ ω, μ ω := by
  have h1 : condEnt μ X Y ≤ condEnt μ B Y := by
    refine Finset.sum_le_sum fun ω _ => ?_
    rcases (hμ ω).eq_or_lt with h | h
    · simp [← h]
    · refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
      have hBY := cell_pos hμ (pr B Y) h
      have hXY := cell_pos hμ (pr X Y) h
      refine logb_le_logb_of_le (by norm_num) (div_pos (cell_pos hμ _ h) hXY) ?_
      refine div_le_div_of_nonneg_left (cell_nonneg hμ _ _) hBY ?_
      refine cell_le_cell hμ (fun ω₁ ω₂ hh => ?_) ω
      have hh2 := (Prod.mk.inj hh).2
      show (X ω₁, Y ω₁) = (X ω₂, Y ω₂)
      rw [hXB ω₁ ω₂ hh, hh2]
  refine h1.trans ?_
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · simp [condEnt]
  have hS : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨B ω₀, hB ω₀⟩
  set p : Ω → ℝ := fun ω => cell μ (pr B Y) ω with hpdef
  set q : Ω → ℝ := fun ω => cell μ Y ω / S.card with hqdef
  have hg := gibbs hμ p q (fun ω h => cell_pos hμ _ h) (fun ω h => div_pos (cell_pos hμ _ h) hS)
  have hsum : ∑ ω, μ ω * (q ω / p ω) ≤ ∑ ω, μ ω := by
    have ht : ∀ ω, pr B Y ω ∈ S ×ˢ (univ.image Y) := fun ω =>
      Finset.mem_product.2 ⟨hB ω, Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩
    set F : δ × β → ℝ := fun w => mass μ Y w.2 / S.card / mass μ (pr B Y) w with hF
    have h2 : ∑ ω, μ ω * (q ω / p ω) = ∑ ω, μ ω * F (pr B Y ω) := rfl
    rw [h2, sum_mul_comp (pr B Y) _ ht F]
    calc ∑ w ∈ S ×ˢ (univ.image Y), mass μ (pr B Y) w * (mass μ Y w.2 / S.card / mass μ (pr B Y) w)
        ≤ ∑ w ∈ S ×ˢ (univ.image Y), mass μ Y w.2 / S.card :=
          Finset.sum_le_sum fun w _ =>
            mul_div_self_le (div_nonneg (mass_nonneg hμ _ _) hS.le)
      _ = ∑ ω, μ ω := by
          rw [Finset.sum_product]
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [← Finset.sum_div,
            sum_mass Y _ (fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ ω))]
          field_simp
  have key : 0 ≤ ∑ ω, μ ω * log (p ω / q ω) := by
    have : ∑ ω, μ ω * (1 - q ω / p ω) = ∑ ω, μ ω - ∑ ω, μ ω * (q ω / p ω) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ω _ => ?_; ring
    linarith
  have hexp : logb 2 S.card * ∑ ω, μ ω - condEnt μ B Y =
      (∑ ω, μ ω * log (p ω / q ω)) / log 2 := by
    unfold condEnt
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rcases (hμ ω).eq_or_lt with h | h
    · simp [← h]
    · have hc := cell_pos hμ Y h
      have hp := cell_pos hμ (pr B Y) h
      simp only [p, q, logb]
      rw [log_div hp.ne' (div_pos hc hS).ne', log_div hc.ne' hS.ne', log_div hc.ne' hp.ne']
      ring
  have : 0 ≤ logb 2 S.card * ∑ ω, μ ω - condEnt μ B Y := by
    rw [hexp]; exact div_nonneg key (log_nonneg (by norm_num))
  linarith

/-- The tail of the conditional information of a label with values in `S`:
`P(log₂(1/P(X | Y)) > x) ≤ |S| · 2^{-x}` (times the total mass). -/
theorem condInfo_tail (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α) (Y : Ω → β) (S : Finset α)
    (hX : ∀ ω, X ω ∈ S) {x : ℝ} (hx : 0 ≤ x) :
    ∑ ω, (if x < logb 2 (cell μ Y ω / cell μ (pr X Y) ω) then μ ω else 0) ≤
      S.card * (2:ℝ) ^ (-x) * ∑ ω, μ ω := by
  have ht : ∀ ω, pr X Y ω ∈ S ×ˢ (univ.image Y) := fun ω =>
    Finset.mem_product.2 ⟨hX ω, Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩
  have h := tail_bound_logb hμ (pr X Y) _ ht (fun w => mass μ Y w.2)
    (fun w => mass_nonneg hμ _ _) hx
  have h2 : ∑ w ∈ S ×ˢ (univ.image Y), mass μ Y w.2 = S.card * ∑ ω, μ ω := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [sum_mass Y _ (fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ ω))]
  rw [h2] at h
  calc _ = ∑ ω, (if x < logb 2 (mass μ Y (pr X Y ω).2 / cell μ (pr X Y) ω) then μ ω else 0) :=
        rfl
    _ ≤ _ := h
    _ = _ := by ring

end Entropy

section KL

theorem mass_pr_le (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → α) (Y : Ω → β) (a : α) (y : β) :
    mass μ (pr A Y) (a, y) ≤ mass μ Y y :=
  mass_le_mass hμ _ _ _ _ fun _ h => (Prod.mk.inj h).2

theorem mass_pr_eq_zero (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → α) (Y : Ω → β) (a : α) (y : β)
    (h : mass μ Y y = 0) : mass μ (pr A Y) (a, y) = 0 :=
  le_antisymm (h ▸ mass_pr_le hμ A Y a y) (mass_nonneg hμ _ _)

/-- Averaging the divergence of the finer conditional law from the coarser one gives the
conditional mutual information. -/
theorem sum_klCond (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    ∑ ω, μ ω * klCond μ A Y Z ω = cmi μ A Y Z := by
  set V := pr Y Z with hVdef
  set L : α × (β × γ) → ℝ := fun w =>
    logb 2 (mass μ (pr A V) w * mass μ Z w.2.2 / (mass μ (pr A Z) (w.1, w.2.2) * mass μ V w.2))
    with hLdef
  set G : β × γ → ℝ := fun v => ∑ a ∈ univ.image A,
    mass μ (pr A V) (a, v) / mass μ V v *
      logb 2 (mass μ (pr A V) (a, v) / mass μ V v / (mass μ (pr A Z) (a, v.2) / mass μ Z v.2))
    with hGdef
  have hV : ∀ ω, V ω ∈ univ.image V := fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ ω)
  have hA : ∀ ω, A ω ∈ univ.image A := fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ ω)
  have h1 : ∑ ω, μ ω * klCond μ A Y Z ω = ∑ ω, μ ω * G (V ω) := rfl
  have h2 : cmi μ A Y Z = ∑ ω, μ ω * L (pr A V ω) := rfl
  rw [h1, h2, sum_mul_comp V _ hV,
    sum_mul_comp (pr A V) ((univ.image A) ×ˢ (univ.image V))
      (fun ω => Finset.mem_product.2 ⟨hA ω, hV ω⟩),
    Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [G]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases eq_or_ne (mass μ V v) 0 with h0 | h0
  · simp [h0, mass_pr_eq_zero hμ A V a v h0]
  · simp only [L]
    rw [← mul_assoc, mul_div_cancel₀ _ h0, div_div_div_eq, mul_comm (mass μ V v)]

/-- The divergence `klCond` is nonnegative. -/
theorem klCond_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → α) (Y : Ω → β) (Z : Ω → γ) (ω : Ω) :
    0 ≤ klCond μ A Y Z ω := by
  set V := pr Y Z with hVdef
  set mv := cell μ V ω with hmvdef
  set mz := cell μ Z ω with hmzdef
  unfold klCond condProb
  rcases eq_or_ne mv 0 with h0 | h0
  · refine le_of_eq (Finset.sum_eq_zero fun a _ => ?_).symm
    have : cell μ (pr Y Z) ω = 0 := h0
    simp [this]
  have hmv : 0 < mv := lt_of_le_of_ne (cell_nonneg hμ _ _) (Ne.symm h0)
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hterm : ∀ a ∈ univ.image A,
      (mass μ (pr A V) (a, V ω) / mv - mass μ (pr A Z) (a, Z ω) / mz) / log 2 ≤
      mass μ (pr A V) (a, V ω) / mv *
        logb 2 (mass μ (pr A V) (a, V ω) / mv / (mass μ (pr A Z) (a, Z ω) / mz)) := by
    intro a _
    set P := mass μ (pr A V) (a, V ω) / mv with hPdef
    set Qa := mass μ (pr A Z) (a, Z ω) / mz with hQadef
    have hP : 0 ≤ P := div_nonneg (mass_nonneg hμ _ _) hmv.le
    have hQ : 0 ≤ Qa := div_nonneg (mass_nonneg hμ _ _) (cell_nonneg hμ _ _)
    rcases hP.eq_or_lt with hP0 | hP0
    · rw [← hP0]; simp only [zero_sub, zero_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hl2.le
    · have hmav : 0 < mass μ (pr A V) (a, V ω) := by
        by_contra hc; push_neg at hc
        have h00 : mass μ (pr A V) (a, V ω) = 0 := le_antisymm hc (mass_nonneg hμ _ _)
        rw [hPdef, h00, zero_div] at hP0; exact lt_irrefl _ hP0
      have hmaz : 0 < mass μ (pr A Z) (a, Z ω) := lt_of_lt_of_le hmav
        (mass_le_mass hμ _ _ _ _ fun ω' h => by
          have h' := Prod.mk.inj h
          have h'' := Prod.mk.inj h'.2
          show (A ω', Z ω') = (a, Z ω)
          rw [h'.1, h''.2])
      have hmz : 0 < mz := lt_of_lt_of_le hmaz (mass_pr_le hμ A Z a (Z ω))
      have hQ0 : 0 < Qa := div_pos hmaz hmz
      have hlog := log_le_sub_one_of_pos (div_pos hQ0 hP0)
      have h2 : log (P / Qa) = - log (Qa / P) := by rw [← log_inv, inv_div]
      have h3 : P * log (Qa / P) ≤ Qa - P := by
        have : P * (Qa / P - 1) = Qa - P := by field_simp
        rw [← this]; exact mul_le_mul_of_nonneg_left hlog hP0.le
      unfold logb
      rw [h2, div_le_iff₀ hl2]
      have : P * (-log (Qa / P) / log 2) * log 2 = - (P * log (Qa / P)) := by
        field_simp
      rw [this]; linarith
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  apply div_nonneg _ hl2.le
  have hsv : ∑ a ∈ univ.image A, mass μ (pr A V) (a, V ω) = mv := sum_mass_pr_fst A V (V ω)
  have hsz : ∑ a ∈ univ.image A, mass μ (pr A Z) (a, Z ω) = mz := sum_mass_pr_fst A Z (Z ω)
  rw [hsv, hsz, div_self h0, sub_nonneg]
  rcases eq_or_ne mz 0 with hz | hz
  · rw [hz]; simp
  · rw [div_self hz]

end KL

section CondExp

/-- The tower property `E[E[F | G]] = E[F]`. -/
theorem sum_condExp (hμ : ∀ ω, 0 ≤ μ ω) (G : Ω → β) (F : Ω → ℝ) :
    ∑ ω, μ ω * condExp μ G F ω = ∑ ω, μ ω * F ω := by
  set S : β → ℝ := fun g => ∑ ω', if G ω' = g then μ ω' * F ω' else 0 with hSdef
  have hG : ∀ ω, G ω ∈ univ.image G := fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ ω)
  set F' : β → ℝ := fun g => S g / mass μ G g with hF'
  have h1 : ∑ ω, μ ω * condExp μ G F ω = ∑ ω, μ ω * F' (G ω) := rfl
  rw [h1, sum_mul_comp G _ hG F']
  have h2 : ∀ g, mass μ G g * (S g / mass μ G g) = S g := by
    intro g
    rcases eq_or_ne (mass μ G g) 0 with h0 | h0
    · have hz := mass_eq_zero hμ h0
      have : S g = 0 := Finset.sum_eq_zero fun ω _ => by
        split_ifs with h
        · simp [hz ω h]
        · rfl
      simp [this]
    · exact mul_div_cancel₀ _ h0
  have h3 : ∑ g ∈ univ.image G, mass μ G g * F' g = ∑ g ∈ univ.image G, S g :=
    Finset.sum_congr rfl fun g _ => h2 g
  rw [h3]
  simp only [hSdef]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_ite_eq]
  simp [hG ω]

theorem condExp_mono (hμ : ∀ ω, 0 ≤ μ ω) (G : Ω → β) {F F' : Ω → ℝ} (h : ∀ ω, F ω ≤ F' ω)
    (ω : Ω) : condExp μ G F ω ≤ condExp μ G F' ω := by
  unfold condExp
  refine div_le_div_of_nonneg_right ?_ (cell_nonneg hμ _ _)
  refine Finset.sum_le_sum fun ω' _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (h ω') (hμ ω')
  · rfl

theorem condExp_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (G : Ω → β) {F : Ω → ℝ} (h : ∀ ω, 0 ≤ F ω)
    (ω : Ω) : 0 ≤ condExp μ G F ω := by
  unfold condExp
  refine div_nonneg (Finset.sum_nonneg fun ω' _ => ?_) (cell_nonneg hμ _ _)
  split_ifs
  · exact mul_nonneg (hμ ω') (h ω')
  · rfl

end CondExp

section Markov

/-- Weighted Markov inequality. -/
theorem markov_weighted {ι : Type*} (s : Finset ι) (w F : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hF : ∀ i ∈ s, 0 ≤ F i) {χ : ℝ} (hχ : 0 < χ) :
    ∑ i ∈ s, (if χ < F i then w i else 0) ≤ (∑ i ∈ s, w i * F i) / χ := by
  rw [le_div_iff₀ hχ, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h.le (hw i hi)
  · simp only [zero_mul]; exact mul_nonneg (hw i hi) (hF i hi)

end Markov

end Halving.MutualInfo
