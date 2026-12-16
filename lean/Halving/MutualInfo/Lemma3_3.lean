module

public import Halving.MutualInfo.Tree
public import Halving.MutualInfo.Numeric

/-!
# Lemma 3.3: the mutual information needed for local conditional independence

Fix a segment and its flag distribution `σ` (here `μ` on a finite set `Ω` of flags).

* **First term of (3.7), estimate (3.10).**  For fixed `j` the conditioning partitions
  `U_i = (X_j, S_i, coarse W_j-cell)` are nested in `i`, `U_{i+B+r}` determines the fine
  variables `A_i = (S_{i+r}, fine W_j-cell)`.  Averaged over the flags, the first term of (3.7) with
  `B_ν = X_{j+r}` is `I(X_{j+r}; A_i | U_i)` (`sum_klCond`, `cmi_comm`), which is at most
  `H(X_{j+r}|U_i) - H(X_{j+r}|U_{i+B+r})`; summed over `i` this is at most
  `(B+r) H(X_{j+r} | X_j)` (`sum_cmi_le`).  The comparison holds inside each value of `X_j`
  (restricted measures), and summing over the nodes with two heavy children uses the entropy bound in the proof of Lemma 3.3:
  `first_terms_le`.
* **Second term of (3.7), estimate (3.11).**  For fixed `i` the partitions `V_j = (S_i, X_j, T)` are
  nested in `j`.  The second term at the sample's `T` is at most the sum over all `T`, i.e. the
  conditional expectation of the divergence (`second_term_le`); its average is
  `I(S_{i+r}; X_{j+r}, fine Z_i-cell | V_j)`, summed over `j` at most `(B+r) H(S_{i+r} | S_i) ≤ (B+r) r`,
  and over the main angular positions (at most `K` on each path) at most `(B+r) r K`:
  `second_terms_le`.
* **Weights.**  With horizontal weight densities at most `c σ` (`c = 2C/Z + 1/ln 2` from the origin-end density in the proof of Proposition 6.2 and
  the bound at the end of the second flag), placed only on nodes with two heavy children, the weighted number of
  positions where a term of (3.7) exceeds `χ` is bounded by Markov's inequality:
  `weighted_count_le` and the assembled `lemma3_3_count`.
-/

@[expose] public section

namespace Halving.MutualInfo

open Finset Real

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
variable {α β γ δ ε ζ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
  [DecidableEq ε] [DecidableEq ζ]

section Basics

theorem Determines.trans {W : Ω → α} {V : Ω → β} {U : Ω → γ} (h₁ : Determines W V)
    (h₂ : Determines V U) : Determines W U :=
  fun ω ω' h => h₂ ω ω' (h₁ ω ω' h)

theorem Determines.prod {W : Ω → α} {V : Ω → β} {U : Ω → γ} (h₁ : Determines W V)
    (h₂ : Determines W U) : Determines W (pr V U) :=
  fun ω ω' h => by
    show (V ω, U ω) = (V ω', U ω')
    rw [h₁ ω ω' h, h₂ ω ω' h]

theorem Determines.refl (W : Ω → α) : Determines W W := fun _ _ h => h

/-- `I(A;Y|Z) = I(Y;A|Z)`. -/
theorem cmi_comm (A : Ω → α) (Y : Ω → β) (Z : Ω → γ) : cmi μ A Y Z = cmi μ Y A Z := by
  unfold cmi
  rw [cell_congr (μ := μ) (W := pr A (pr Y Z)) (V := pr Y (pr A Z))
    (fun ω ω' h => by
      have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
      show (Y ω, (A ω, Z ω)) = (Y ω', (A ω', Z ω')); rw [h1.1, h2.1, h2.2])
    (fun ω ω' h => by
      have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
      show (A ω, (Y ω, Z ω)) = (A ω', (Y ω', Z ω')); rw [h1.1, h2.1, h2.2])]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [mul_comm (cell μ (pr A Z) ω)]

/-- `I(Y;A|Z) ≤ H(Y|Z) - H(Y|U')` when `U'` determines `(A, Z)`. -/
theorem cmi_le_sub (hμ : ∀ ω, 0 ≤ μ ω) (Y : Ω → α) (A : Ω → β) (Z : Ω → γ) {U' : Ω → δ}
    (h : Determines U' (pr A Z)) : cmi μ Y A Z ≤ condEnt μ Y Z - condEnt μ Y U' := by
  rw [cmi_eq_sub hμ]
  linarith [condEnt_anti hμ Y h]

/-- Telescoping with lag `L` for a nonincreasing nonnegative sequence. -/
theorem sum_sub_shift_le (h : ℕ → ℝ) (hanti : ∀ i, h (i + 1) ≤ h i) (hnn : ∀ i, 0 ≤ h i)
    (L N : ℕ) : ∑ i ∈ range N, (h i - h (i + L)) ≤ L * h 0 := by
  have key : ∑ i ∈ range N, (h i - h (i + L)) = ∑ i ∈ range L, (h i - h (N + i)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : ∑ i ∈ range L, (h (N + i) - h (N + i + 1)) = h N - h (N + L) :=
        Finset.sum_range_sub' (fun i => h (N + i)) L
      have h2 : ∑ i ∈ range L, (h i - h (N + 1 + i)) =
          ∑ i ∈ range L, (h i - h (N + i)) + ∑ i ∈ range L, (h (N + i) - h (N + i + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show N + 1 + i = N + i + 1 by omega]; ring
      rw [h2, h1]
  have hant : Antitone h := antitone_nat_of_succ_le hanti
  rw [key]
  calc ∑ i ∈ range L, (h i - h (N + i)) ≤ ∑ i ∈ range L, h 0 :=
        Finset.sum_le_sum fun i _ => by linarith [hant (Nat.zero_le i), hnn (N + i)]
    _ = L * h 0 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem determines_shift {U : ℕ → Ω → γ} (hU : ∀ i, Determines (U (i + 1)) (U i)) (i : ℕ) :
    ∀ k, Determines (U (i + k)) (U i)
  | 0 => Determines.refl _
  | k + 1 => (hU (i + k)).trans (determines_shift hU i k)

theorem determines_zero {U : ℕ → Ω → γ} (hU : ∀ i, Determines (U (i + 1)) (U i)) (i : ℕ) :
    Determines (U i) (U 0) := by
  have := determines_shift hU 0 i
  rwa [zero_add] at this

/-- The telescoping estimate behind (3.10) and (3.11): if the conditioning partitions `U_i` are
nested, `U_0` determines `X₀` and `U_{i+L}` determines `A_i`, then
`∑_i I(Y; A_i | U_i) ≤ L · H(Y | X₀)`. -/
theorem sum_cmi_le (hμ : ∀ ω, 0 ≤ μ ω) (Y : Ω → α) (X0 : Ω → β) (U : ℕ → Ω → γ)
    (A : ℕ → Ω → δ) (L : ℕ) (hU : ∀ i, Determines (U (i + 1)) (U i))
    (hU0 : Determines (U 0) X0) (hA : ∀ i, Determines (U (i + L)) (A i)) (N : ℕ) :
    ∑ i ∈ range N, cmi μ Y (A i) (U i) ≤ L * condEnt μ Y X0 := by
  set h : ℕ → ℝ := fun i => condEnt μ Y (U i) with hh
  have h1 : ∀ i, cmi μ Y (A i) (U i) ≤ h i - h (i + L) :=
    fun i => cmi_le_sub hμ Y (A i) (U i) ((hA i).prod (determines_shift hU i L))
  calc ∑ i ∈ range N, cmi μ Y (A i) (U i) ≤ ∑ i ∈ range N, (h i - h (i + L)) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ ≤ L * h 0 := sum_sub_shift_le h (fun i => condEnt_anti hμ Y (hU i))
        (fun i => condEnt_nonneg hμ Y _) L N
    _ ≤ L * condEnt μ Y X0 :=
        mul_le_mul_of_nonneg_left (condEnt_anti hμ Y hU0) (Nat.cast_nonneg L)

end Basics

section Restrict

/-- `μ` restricted to an event. -/
def restrict (μ : Ω → ℝ) (P : Ω → Prop) [DecidablePred P] : Ω → ℝ :=
  fun ω => if P ω then μ ω else 0

/-- The event `P` is a function of `Z`. -/
def Respects (Z : Ω → α) (P : Ω → Prop) : Prop := ∀ ω ω', Z ω = Z ω' → (P ω ↔ P ω')

variable {P : Ω → Prop} [DecidablePred P]

theorem restrict_nonneg (hμ : ∀ ω, 0 ≤ μ ω) : ∀ ω, 0 ≤ restrict μ P ω := fun ω => by
  unfold restrict; split_ifs <;> simp [hμ ω]

theorem Respects.of_determines {Z : Ω → α} {W : Ω → β} (hP : Respects Z P)
    (h : Determines W Z) : Respects W P :=
  fun ω ω' hw => hP ω ω' (h ω ω' hw)

theorem mass_restrict {W : Ω → α} {b : α} (h : ∀ ω, W ω = b → P ω) :
    mass (restrict μ P) W b = mass μ W b := by
  unfold mass restrict
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hw : W ω = b
  · simp [hw, h ω hw]
  · simp [hw]

theorem cell_restrict {W : Ω → α} (hP : Respects W P) {ω : Ω} (hω : P ω) :
    cell (restrict μ P) W ω = cell μ W ω :=
  mass_restrict fun ω' hw => (hP ω' ω hw).2 hω

theorem klCond_restrict (A : Ω → α) (Y : Ω → β) {Z : Ω → γ} (hP : Respects Z P) {ω : Ω}
    (hω : P ω) : klCond (restrict μ P) A Y Z ω = klCond μ A Y Z ω := by
  have hYZ : ∀ ω', pr Y Z ω' = pr Y Z ω → P ω' := fun ω' h =>
    (hP ω' ω (Prod.mk.inj h).2).2 hω
  unfold klCond condProb cell
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mass_restrict (W := pr A (pr Y Z)) (fun ω' h => hYZ ω' (Prod.mk.inj h).2),
    mass_restrict hYZ,
    mass_restrict (W := pr A Z) (fun ω' h => (hP ω' ω (Prod.mk.inj h).2).2 hω),
    mass_restrict (W := Z) (fun ω' h => (hP ω' ω h).2 hω)]

/-- The restricted average of the divergence is the conditional mutual information of the
restricted measure. -/
theorem sum_restrict_klCond (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → α) (Y : Ω → β) {Z : Ω → γ}
    (hP : Respects Z P) :
    ∑ ω, restrict μ P ω * klCond μ A Y Z ω = cmi (restrict μ P) A Y Z := by
  rw [← sum_klCond (restrict_nonneg hμ) A Y Z]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : P ω
  · rw [klCond_restrict A Y hP hω]
  · simp [restrict, hω]

theorem condEnt_restrict (X : Ω → α) {Y : Ω → β} (hP : Respects Y P) :
    condEnt (restrict μ P) X Y =
      ∑ ω, restrict μ P ω * logb 2 (cell μ Y ω / cell μ (pr X Y) ω) := by
  unfold condEnt
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : P ω
  · rw [cell_restrict hP hω, cell_restrict (hP.of_determines (determines_pr_snd X Y)) hω]
  · simp [restrict, hω]

/-- The tower property restricted to an event that is a function of `G`. -/
theorem sum_restrict_condExp (hμ : ∀ ω, 0 ≤ μ ω) {G : Ω → α} (hP : Respects G P)
    (F : Ω → ℝ) :
    ∑ ω, restrict μ P ω * condExp μ G F ω = ∑ ω, restrict μ P ω * F ω := by
  rw [← sum_condExp (restrict_nonneg hμ) G F]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : P ω
  · congr 1
    unfold condExp
    rw [cell_restrict hP hω]
    congr 1
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hg : G ω' = G ω
    · simp [restrict, hg, (hP ω' ω hg).2 hω]
    · simp [hg]
  · simp [restrict, hω]

end Restrict

section FirstTerm

open Classical in
/-- **(3.10) summed over `i`, then over the horizontal nodes with both children of probability at least `θ` (proof of
Proposition 6.2), using the entropy bound in the proof of Lemma 3.3.**
For each `j` let `U j i` (`i = 0, 1, …`) be the nested partitions `(X_j, S_i, coarse W_j-cell)` and
`A j i` the fine variables `(S_{i+r}, fine W_j-cell)`, determined by `U j (i + L)` (`L = B + r`).
The first term of (3.7), with `B_ν = X_{j+r}`, averaged over the flags whose `X_j` has two
children of probability at least `θ`, summed over all `i < N` and `j < J`, is at most
`L (r log₂(1/θ) + 2^{r+1}/ln 2)`. -/
theorem first_terms_le (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (X : ℕ → Ω → ℕ)
    (hX : DyadicCells X) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (r L J N : ℕ)
    (U : ℕ → ℕ → Ω → γ) (A : ℕ → ℕ → Ω → δ)
    (hU : ∀ j i, Determines (U j (i + 1)) (U j i)) (hU0 : ∀ j, Determines (U j 0) (X j))
    (hA : ∀ j i, Determines (U j (i + L)) (A j i)) :
    ∑ j ∈ range J, ∑ i ∈ range N, ∑ ω,
      (if (ofCells hμ hμ1 X hX).HeavyPair θ j (X j ω) then μ ω else 0) *
        klCond μ (A j i) (X (j + r)) (U j i) ω ≤
      L * (r * logb 2 (1 / θ) + 2 ^ (r + 1) / log 2) := by
  set T := ofCells hμ hμ1 X hX with hT
  have hj : ∀ j, ∑ i ∈ range N, ∑ ω,
      (if T.HeavyPair θ j (X j ω) then μ ω else 0) * klCond μ (A j i) (X (j + r)) (U j i) ω ≤
      L * ∑ n ∈ range (2 ^ j), (if T.HeavyPair θ j n then T.went r j n else 0) := by
    intro j
    set P : Ω → Prop := fun ω => T.HeavyPair θ j (X j ω) with hPdef
    have hPX : Respects (X j) P := fun ω ω' h => by simp only [hPdef, h]
    have hPU : ∀ i, Respects (U j i) P := fun i =>
      hPX.of_determines ((determines_zero (hU j) i).trans (hU0 j))
    have h1 : ∀ i, ∑ ω, (if T.HeavyPair θ j (X j ω) then μ ω else 0) *
        klCond μ (A j i) (X (j + r)) (U j i) ω = cmi (restrict μ P) (X (j + r)) (A j i) (U j i) := by
      intro i
      rw [← cmi_comm, ← sum_restrict_klCond hμ (A j i) (X (j + r)) (hPU i)]
      rfl
    simp only [h1]
    have h2 := sum_cmi_le (restrict_nonneg hμ (P := P)) (X (j + r)) (X j) (U j) (A j) L (hU j)
      (hU0 j) (hA j) N
    refine h2.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg L))
    rw [condEnt_restrict _ hPX]
    have hc : cell μ (pr (X (j + r)) (X j)) = cell μ (X (j + r)) :=
      cell_congr (determines_pr_fst _ _) (fun ω ω' h => by
        show (X (j + r) ω, X j ω) = (X (j + r) ω', X j ω')
        rw [← hX.anc j ω r, ← hX.anc j ω' r, h])
    rw [hc]
    exact sum_restrict_condInfo_eq hμ hμ1 X hX (fun n => T.HeavyPair θ j n) j r
  calc _ ≤ ∑ j ∈ range J, L * ∑ n ∈ range (2 ^ j), (if T.HeavyPair θ j n then T.went r j n else 0) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = L * ∑ j ∈ range J, ∑ n ∈ range (2 ^ j), (if T.HeavyPair θ j n then T.went r j n else 0) :=
        by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (T.sum_went_heavyPair_le hθ hθ1 r J) (Nat.cast_nonneg L)

end FirstTerm

section SecondTerm

/-- The second term of (3.7) at the sample `ω`: the conditional average, given `G`, of the divergence
on the sample's cell `V ω` only.  Summing over all cells bounds it by the full conditional
average. -/
theorem second_term_le (hμ : ∀ ω, 0 ≤ μ ω) (G : Ω → α) (A : Ω → β) (Y : Ω → γ) (V : Ω → δ)
    (ω : Ω) :
    condExp μ G (fun ω' => if V ω' = V ω then klCond μ A Y V ω' else 0) ω ≤
      condExp μ G (klCond μ A Y V) ω :=
  condExp_mono hμ G (fun ω' => by
    split_ifs
    · exact le_rfl
    · exact klCond_nonneg hμ A Y V ω') ω

theorem second_term_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (G : Ω → α) (A : Ω → β) (Y : Ω → γ) (V : Ω → δ)
    (ω : Ω) :
    0 ≤ condExp μ G (fun ω' => if V ω' = V ω then klCond μ A Y V ω' else 0) ω :=
  condExp_nonneg hμ G (fun ω' => by
    split_ifs
    · exact klCond_nonneg hμ A Y V ω'
    · exact le_rfl) ω

/-- `H(S_{k+r} | S_k) ≤ r` (times the mass) for dyadic angular cells. -/
theorem condEnt_dyadic_le (hμ : ∀ ω, 0 ≤ μ ω) (S : ℕ → Ω → ℕ) (hS : DyadicCells S) (k r : ℕ) :
    condEnt μ (S (k + r)) (S k) ≤ r * ∑ ω, μ ω := by
  have h := condEnt_le_logb_card hμ (S (k + r)) (S k) (fun ω => S (k + r) ω % 2 ^ r)
    (range (2 ^ r)) (fun ω => Finset.mem_range.2 (Nat.mod_lt _ (by positivity)))
    (fun ω ω' hh => by
      have h1 := Prod.mk.inj hh
      have e1 := Nat.div_add_mod' (S (k + r) ω) (2 ^ r)
      have e2 := Nat.div_add_mod' (S (k + r) ω') (2 ^ r)
      rw [hS.anc k ω r] at e1
      rw [hS.anc k ω' r] at e2
      have h1a : S (k + r) ω % 2 ^ r = S (k + r) ω' % 2 ^ r := h1.1
      rw [← e1, ← e2, h1a, h1.2])
  rw [Finset.card_range, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one
    (by norm_num), mul_one] at h
  exact h

open Classical in
/-- **(3.11) summed over `j`, then over the main angular positions.**  For each `i` let `V i j`
(`j = 0, 1, …`) be the nested partitions `(S_i, X_j, T)` (`T` the coarse `Z_i`-cell), `Y i j` the fine
variables `(X_{j+r}, fine Z_i-cell)` determined by `V i (j + L)`, and `G i j` the conditioning
`(S_i, X_j, H, X_{j+r})` of the outer average in (3.7).  If every path meets at most `K` main
positions `i < I`, the second terms of (3.7) at the main positions, summed over `j < J` and
averaged, are at most `L r K`. -/
theorem second_terms_le (hμ : ∀ ω, 0 ≤ μ ω) (S : ℕ → Ω → ℕ) (hS : DyadicCells S)
    (main : ℕ → ℕ → Prop) {K : ℝ} (r L I J : ℕ)
    (hK : ∀ ω, ∑ i ∈ range I, (if main i (S i ω) then (1:ℝ) else 0) ≤ K)
    (V : ℕ → ℕ → Ω → γ) (Y : ℕ → ℕ → Ω → δ) (G : ℕ → ℕ → Ω → ε)
    (hV : ∀ i j, Determines (V i (j + 1)) (V i j)) (hV0 : ∀ i, Determines (V i 0) (S i))
    (hY : ∀ i j, Determines (V i (j + L)) (Y i j)) (hG : ∀ i j, Determines (G i j) (S i)) :
    ∑ i ∈ range I, ∑ j ∈ range J, ∑ ω, (if main i (S i ω) then μ ω else 0) *
      condExp μ (G i j) (fun ω' => if V i j ω' = V i j ω then
        klCond μ (S (i + r)) (Y i j) (V i j) ω' else 0) ω ≤
      L * r * K * ∑ ω, μ ω := by
  have hi : ∀ i, ∑ j ∈ range J, ∑ ω, (if main i (S i ω) then μ ω else 0) *
      condExp μ (G i j) (fun ω' => if V i j ω' = V i j ω then
        klCond μ (S (i + r)) (Y i j) (V i j) ω' else 0) ω ≤
      L * r * ∑ ω, (if main i (S i ω) then μ ω else 0) := by
    intro i
    set P : Ω → Prop := fun ω => main i (S i ω) with hPdef
    have hPS : Respects (S i) P := fun ω ω' h => by simp only [hPdef, h]
    have hPV : ∀ j, Respects (V i j) P := fun j =>
      hPS.of_determines ((determines_zero (hV i) j).trans (hV0 i))
    have hj : ∀ j, ∑ ω, (if main i (S i ω) then μ ω else 0) *
        condExp μ (G i j) (fun ω' => if V i j ω' = V i j ω then
          klCond μ (S (i + r)) (Y i j) (V i j) ω' else 0) ω ≤
        cmi (restrict μ P) (S (i + r)) (Y i j) (V i j) := by
      intro j
      rw [← sum_restrict_klCond hμ (S (i + r)) (Y i j) (hPV j),
        ← sum_restrict_condExp hμ (hPS.of_determines (hG i j))]
      refine Finset.sum_le_sum fun ω _ => ?_
      exact mul_le_mul_of_nonneg_left (second_term_le hμ _ _ _ _ ω) (restrict_nonneg hμ (P := P) ω)
    calc _ ≤ ∑ j ∈ range J, cmi (restrict μ P) (S (i + r)) (Y i j) (V i j) :=
          Finset.sum_le_sum fun j _ => hj j
      _ ≤ L * condEnt (restrict μ P) (S (i + r)) (S i) :=
          sum_cmi_le (restrict_nonneg hμ) (S (i + r)) (S i) (V i) (Y i) L (hV i) (hV0 i) (hY i) J
      _ ≤ L * (r * ∑ ω, restrict μ P ω) :=
          mul_le_mul_of_nonneg_left (condEnt_dyadic_le (restrict_nonneg hμ) S hS i r)
            (Nat.cast_nonneg L)
      _ = L * r * ∑ ω, (if main i (S i ω) then μ ω else 0) := by
          rw [mul_assoc]; rfl
  calc _ ≤ ∑ i ∈ range I, L * r * ∑ ω, (if main i (S i ω) then μ ω else 0) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = L * r * ∑ ω, μ ω * ∑ i ∈ range I, (if main i (S i ω) then (1:ℝ) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
    _ ≤ L * r * ∑ ω, μ ω * K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hK ω) (hμ ω)) (by positivity)
    _ = L * r * K * ∑ ω, μ ω := by rw [← Finset.sum_mul]; ring

end SecondTerm

section Weights

open Classical in
/-- **Weighted Markov count.**  Horizontal weights `ν j` (both endpoints together) of density at
most `c` relative to `σ` and carried by the nodes `HP j (X j ·)`; the positions are the main
angular positions.  The weighted number of positions where the sum `F1 + F2` of the two terms of
(3.7) exceeds `χ` is at most `(c/χ)` times the sum of the first terms over the nodes plus the sum
of the second terms over the main positions. -/
theorem weighted_count_le (hμ : ∀ ω, 0 ≤ μ ω) (X S : ℕ → Ω → ℕ) (HP main : ℕ → ℕ → Prop)
    (I J : ℕ) (ν : ℕ → Ω → ℝ) {c χ : ℝ} (hc : 0 ≤ c) (hχ : 0 < χ) (hν0 : ∀ j ω, 0 ≤ ν j ω)
    (hν : ∀ j ω, ν j ω ≤ c * (if HP j (X j ω) then μ ω else 0))
    (F1 F2 : ℕ → ℕ → Ω → ℝ) (hF1 : ∀ i j ω, 0 ≤ F1 i j ω) (hF2 : ∀ i j ω, 0 ≤ F2 i j ω) :
    ∑ j ∈ range J, ∑ ω, ν j ω * ∑ i ∈ range I,
        (if main i (S i ω) ∧ χ < F1 i j ω + F2 i j ω then (1:ℝ) else 0) ≤
      c / χ * (∑ j ∈ range J, ∑ i ∈ range I, ∑ ω,
          (if HP j (X j ω) then μ ω else 0) * F1 i j ω +
        ∑ i ∈ range I, ∑ j ∈ range J, ∑ ω,
          (if main i (S i ω) then μ ω else 0) * F2 i j ω) := by
  -- pointwise: indicator ≤ [main] (F1 + F2) / χ, then the density bound
  have hpt : ∀ i j ω, ν j ω * (if main i (S i ω) ∧ χ < F1 i j ω + F2 i j ω then (1:ℝ) else 0) ≤
      c / χ * ((if HP j (X j ω) then μ ω else 0) * F1 i j ω +
        (if main i (S i ω) then μ ω else 0) * F2 i j ω) := by
    intro i j ω
    have hm : 0 ≤ (if HP j (X j ω) then μ ω else 0) := by split_ifs <;> simp [hμ ω]
    by_cases h : main i (S i ω) ∧ χ < F1 i j ω + F2 i j ω
    · rw [if_pos h, mul_one]
      have h1 : ν j ω ≤ c * (if HP j (X j ω) then μ ω else 0) * ((F1 i j ω + F2 i j ω) / χ) := by
        have : 1 ≤ (F1 i j ω + F2 i j ω) / χ := by rw [le_div_iff₀ hχ]; linarith [h.2]
        calc ν j ω ≤ c * (if HP j (X j ω) then μ ω else 0) := hν j ω
          _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hc hm) this
      have h2 : (if HP j (X j ω) then μ ω else 0) * F2 i j ω ≤
          (if main i (S i ω) then μ ω else 0) * F2 i j ω := by
        rw [if_pos h.1]
        refine mul_le_mul_of_nonneg_right ?_ (hF2 i j ω)
        split_ifs <;> simp [hμ ω]
      calc ν j ω ≤ c * (if HP j (X j ω) then μ ω else 0) * ((F1 i j ω + F2 i j ω) / χ) := h1
        _ = c / χ * ((if HP j (X j ω) then μ ω else 0) * F1 i j ω +
              (if HP j (X j ω) then μ ω else 0) * F2 i j ω) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hc hχ.le)
    · rw [if_neg h, mul_zero]
      refine mul_nonneg (div_nonneg hc hχ.le) (add_nonneg (mul_nonneg hm (hF1 i j ω)) ?_)
      exact mul_nonneg (by split_ifs <;> simp [hμ ω]) (hF2 i j ω)
  calc _ = ∑ j ∈ range J, ∑ i ∈ range I, ∑ ω,
        ν j ω * (if main i (S i ω) ∧ χ < F1 i j ω + F2 i j ω then (1:ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ range J, ∑ i ∈ range I, ∑ ω, c / χ * ((if HP j (X j ω) then μ ω else 0) * F1 i j ω +
          (if main i (S i ω) then μ ω else 0) * F2 i j ω) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ω _ =>
          hpt i j ω
    _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        congr 1
        rw [Finset.sum_comm]

end Weights

section OneSegment

open Classical in
/-- **Lemma 3.3 assembled for one segment.**  Notation as in `first_terms_le` and
`second_terms_le`; `θ = 2^{-C₁₃ K}` is the lower bound for both horizontal children in the proof of Proposition 6.2, so the
weights `ν j` (density at most `c`, carried by the nodes with two children of probability at least
`θ`) see only such nodes.  The weighted number of main angular positions at which a term of (3.7)
exceeds `χ` is at most `(c/χ) · L (r C₁₃ K + 2^{r+1}/ln 2 + r K)`. -/
theorem lemma3_3_count (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (X S : ℕ → Ω → ℕ)
    (hX : DyadicCells X) (hS : DyadicCells S) {C13 K c χ : ℝ} (hC13 : 0 ≤ C13) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hχ : 0 < χ) (main : ℕ → ℕ → Prop) (r L I J : ℕ)
    (hmain : ∀ ω, ∑ i ∈ range I, (if main i (S i ω) then (1:ℝ) else 0) ≤ K)
    (U : ℕ → ℕ → Ω → γ) (A : ℕ → ℕ → Ω → δ)
    (hU : ∀ j i, Determines (U j (i + 1)) (U j i)) (hU0 : ∀ j, Determines (U j 0) (X j))
    (hA : ∀ j i, Determines (U j (i + L)) (A j i))
    (V : ℕ → ℕ → Ω → γ) (Y : ℕ → ℕ → Ω → δ) (G : ℕ → ℕ → Ω → ε)
    (hV : ∀ i j, Determines (V i (j + 1)) (V i j)) (hV0 : ∀ i, Determines (V i 0) (S i))
    (hY : ∀ i j, Determines (V i (j + L)) (Y i j)) (hG : ∀ i j, Determines (G i j) (S i))
    (ν : ℕ → Ω → ℝ) (hν0 : ∀ j ω, 0 ≤ ν j ω)
    (hν : ∀ j ω, ν j ω ≤ c * (if (ofCells hμ hμ1 X hX).HeavyPair ((2:ℝ) ^ (-(C13 * K))) j (X j ω)
      then μ ω else 0)) :
    ∑ j ∈ range J, ∑ ω, ν j ω * ∑ i ∈ range I,
        (if main i (S i ω) ∧ χ < klCond μ (A j i) (X (j + r)) (U j i) ω +
            condExp μ (G i j) (fun ω' => if V i j ω' = V i j ω then
              klCond μ (S (i + r)) (Y i j) (V i j) ω' else 0) ω then (1:ℝ) else 0) ≤
      c / χ * (L * (r * (C13 * K) + 2 ^ (r + 1) / log 2) + L * r * K) := by
  set θ : ℝ := (2:ℝ) ^ (-(C13 * K)) with hθdef
  have hθ : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by nlinarith)
  have hlog : logb 2 (1 / θ) = C13 * K := by
    rw [hθdef, one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.logb_rpow (by norm_num)
      (by norm_num)]
  have h := weighted_count_le hμ X S (fun j n => (ofCells hμ hμ1 X hX).HeavyPair θ j n) main I J ν
    hc hχ hν0 hν (fun i j ω => klCond μ (A j i) (X (j + r)) (U j i) ω)
    (fun i j ω => condExp μ (G i j) (fun ω' => if V i j ω' = V i j ω then
      klCond μ (S (i + r)) (Y i j) (V i j) ω' else 0) ω)
    (fun i j ω => klCond_nonneg hμ _ _ _ ω) (fun i j ω => second_term_nonneg hμ _ _ _ _ ω)
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (div_nonneg hc hχ.le))
  · have := first_terms_le hμ hμ1 X hX hθ hθ1 r L J I U A hU hU0 hA
    rw [hlog] at this
    exact this
  · have := second_terms_le hμ S hS main r L I J hmain V Y G hV hV0 hY hG
    rw [hμ1, mul_one] at this
    exact this

end OneSegment

end Halving.MutualInfo
