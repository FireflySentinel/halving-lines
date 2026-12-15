import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Finite flag spaces and the dyadic slope tree

Common framework for Lemma 4.4, §4.3 of the paper.  The flags form a finite probability space
`Ω` with positive weights `μ`.  The slope tree is encoded by integer keys: `key i ω` is the
index of the level-`i` dyadic slope cell containing the slope of `ω`, so that
`key (i+1) ω / 2 = key i ω`.  For a labelling `P : Ω → β` (the point of the flag) the
`P`-conditional cell of `ω` at level `i` is the set of flags with the same point and the same
level-`i` key.  Taking `P` constant gives the unconditional quantities.
-/

namespace Halving.Segments

open Finset Real
open scoped Classical

noncomputable section

section Fiber

variable {Ω γ : Type*} [Fintype Ω]

/-- Fiberwise comparison of weighted sums: if `h ≥ 0` is constant on the fibers of `φ`, and on
every fiber where `h > 0` the `μ`-weighted sum of `g` is at most that of `g'`, then the same
holds after weighting by `h`. -/
theorem sum_le_sum_of_fiber (φ : Ω → γ) (μ h g g' : Ω → ℝ)
    (hh : ∀ ω ω', φ ω' = φ ω → h ω' = h ω) (h0 : ∀ ω, 0 ≤ h ω)
    (hfib : ∀ ω₀, 0 < h ω₀ →
      ∑ ω ∈ univ.filter (fun ω => φ ω = φ ω₀), μ ω * g ω ≤
        ∑ ω ∈ univ.filter (fun ω => φ ω = φ ω₀), μ ω * g' ω) :
    ∑ ω, μ ω * h ω * g ω ≤ ∑ ω, μ ω * h ω * g' ω := by
  have hmap : ∀ x ∈ (univ : Finset Ω), φ x ∈ univ.image φ :=
    fun x _ => mem_image_of_mem φ (mem_univ x)
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun ω => μ ω * h ω * g ω),
    ← Finset.sum_fiberwise_of_maps_to hmap (fun ω => μ ω * h ω * g' ω)]
  refine Finset.sum_le_sum fun c hc => ?_
  obtain ⟨ω₀, -, rfl⟩ := mem_image.mp hc
  have hk : ∀ f : Ω → ℝ, ∑ ω ∈ univ.filter (fun ω => φ ω = φ ω₀), μ ω * h ω * f ω
      = h ω₀ * ∑ ω ∈ univ.filter (fun ω => φ ω = φ ω₀), μ ω * f ω := by
    intro f
    rw [mul_sum]
    refine sum_congr rfl fun ω hω => ?_
    rw [hh ω₀ ω (mem_filter.mp hω).2]; ring
  rw [hk g, hk g']
  rcases (h0 ω₀).lt_or_eq with hp | hp
  · exact mul_le_mul_of_nonneg_left (hfib ω₀ hp) hp.le
  · rw [← hp]; simp

end Fiber

/-- A finite flag space with positive weights summing to one, and a dyadic slope tree given by
integer keys. -/
structure FlagTree (Ω : Type*) [Fintype Ω] where
  μ : Ω → ℝ
  μ_pos : ∀ ω, 0 < μ ω
  μ_sum : ∑ ω, μ ω = 1
  key : ℕ → Ω → ℤ
  key_succ : ∀ i ω, key (i + 1) ω / 2 = key i ω
  key_zero : ∀ ω ω', key 0 ω = key 0 ω'

namespace FlagTree

variable {Ω : Type*} [Fintype Ω] (T : FlagTree Ω) {β : Type*} (P : Ω → β)

/-! ### Keys -/

theorem key_eq_of_add (i d : ℕ) {ω ω' : Ω} (h : T.key (i + d) ω' = T.key (i + d) ω) :
    T.key i ω' = T.key i ω := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih
    rw [← T.key_succ (i + d) ω', ← T.key_succ (i + d) ω]
    rw [show i + d + 1 = i + (d + 1) by omega, h]

theorem key_eq_of_le {i j : ℕ} (hij : i ≤ j) {ω ω' : Ω} (h : T.key j ω' = T.key j ω) :
    T.key i ω' = T.key i ω := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact T.key_eq_of_add i d h

/-- `ω` takes the left child at level `i`. -/
def IsLeft (i : ℕ) (ω : Ω) : Prop := T.key (i + 1) ω = 2 * T.key i ω

theorem child_cases (i : ℕ) (ω : Ω) :
    T.key (i + 1) ω = 2 * T.key i ω ∨ T.key (i + 1) ω = 2 * T.key i ω + 1 := by
  have h2 := T.key_succ i ω
  omega

theorem not_isLeft_iff (i : ℕ) (ω : Ω) :
    ¬ T.IsLeft i ω ↔ T.key (i + 1) ω = 2 * T.key i ω + 1 := by
  unfold IsLeft
  rcases T.child_cases i ω with h | h <;> constructor <;> intro h' <;> omega

/-! ### Cells and masses -/

/-- Total weight of a set of flags. -/
def mass (s : Finset Ω) : ℝ := ∑ ω ∈ s, T.μ ω

theorem mass_nonneg (s : Finset Ω) : 0 ≤ T.mass s :=
  sum_nonneg fun ω _ => (T.μ_pos ω).le

theorem mass_pos {s : Finset Ω} {ω : Ω} (h : ω ∈ s) : 0 < T.mass s :=
  sum_pos' (fun ω _ => (T.μ_pos ω).le) ⟨ω, h, T.μ_pos ω⟩

theorem mass_mono {s t : Finset Ω} (h : s ⊆ t) : T.mass s ≤ T.mass t :=
  sum_le_sum_of_subset_of_nonneg h fun ω _ _ => (T.μ_pos ω).le

theorem mass_univ : T.mass univ = 1 := T.μ_sum

/-- The `P`-conditional cell of `ω` at level `i`. -/
def cellP (i : ℕ) (ω : Ω) : Finset Ω :=
  univ.filter fun ω' => P ω' = P ω ∧ T.key i ω' = T.key i ω

theorem mem_cellP {i : ℕ} {ω ω' : Ω} :
    ω' ∈ T.cellP P i ω ↔ P ω' = P ω ∧ T.key i ω' = T.key i ω := by
  simp [cellP]

theorem self_mem_cellP (i : ℕ) (ω : Ω) : ω ∈ T.cellP P i ω := by
  simp [cellP]

theorem cellP_congr {i : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P i ω) :
    T.cellP P i ω' = T.cellP P i ω := by
  rw [mem_cellP] at h
  ext x
  simp only [mem_cellP, h.1, h.2]

theorem cellP_mono {i j : ℕ} (hij : i ≤ j) (ω : Ω) : T.cellP P j ω ⊆ T.cellP P i ω := by
  intro x hx
  rw [mem_cellP] at hx ⊢
  exact ⟨hx.1, T.key_eq_of_le hij hx.2⟩

/-- Mass of the `P`-conditional cell. -/
def cmP (i : ℕ) (ω : Ω) : ℝ := T.mass (T.cellP P i ω)

theorem cmP_pos (i : ℕ) (ω : Ω) : 0 < T.cmP P i ω := T.mass_pos (T.self_mem_cellP P i ω)

theorem cmP_congr {i : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P i ω) : T.cmP P i ω' = T.cmP P i ω := by
  unfold cmP; rw [T.cellP_congr P h]

theorem cmP_anti {i j : ℕ} (hij : i ≤ j) (ω : Ω) : T.cmP P j ω ≤ T.cmP P i ω :=
  T.mass_mono (T.cellP_mono P hij ω)

/-- The left half inside the conditional cell. -/
def leftSet (i : ℕ) (ω : Ω) : Finset Ω := (T.cellP P i ω).filter fun ω' => T.IsLeft i ω'

/-- `P`-conditional probability of the left child. -/
def leftP (i : ℕ) (ω : Ω) : ℝ := T.mass (T.leftSet P i ω) / T.cmP P i ω

/-- `P`-conditional probability of the child actually taken. -/
def pP (i : ℕ) (ω : Ω) : ℝ := T.cmP P (i + 1) ω / T.cmP P i ω

/-- `P`-conditional information (in bits) of the step at level `i`. -/
def infoP (i : ℕ) (ω : Ω) : ℝ := -logb 2 (T.pP P i ω)

theorem leftSet_congr {i : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P i ω) :
    T.leftSet P i ω' = T.leftSet P i ω := by
  unfold leftSet; rw [T.cellP_congr P h]

theorem leftP_congr {i : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P i ω) :
    T.leftP P i ω' = T.leftP P i ω := by
  unfold leftP; rw [T.leftSet_congr P h, T.cmP_congr P h]

theorem leftP_nonneg (i : ℕ) (ω : Ω) : 0 ≤ T.leftP P i ω :=
  div_nonneg (T.mass_nonneg _) (T.cmP_pos P i ω).le

theorem mass_leftSet_le (i : ℕ) (ω : Ω) : T.mass (T.leftSet P i ω) ≤ T.cmP P i ω :=
  T.mass_mono (filter_subset _ _)

theorem leftP_le_one (i : ℕ) (ω : Ω) : T.leftP P i ω ≤ 1 :=
  (div_le_one (T.cmP_pos P i ω)).2 (T.mass_leftSet_le P i ω)

theorem cellP_succ_eq_left {i : ℕ} {ω : Ω} (h : T.IsLeft i ω) :
    T.cellP P (i + 1) ω = T.leftSet P i ω := by
  unfold IsLeft at h
  ext x
  rw [leftSet, mem_filter, mem_cellP, mem_cellP]
  unfold IsLeft
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : T.key i x = T.key i ω := T.key_eq_of_le (Nat.le_succ i) h2
    exact ⟨⟨h1, h3⟩, by rw [h2, h, h3]⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨h1, by rw [h2, h, h3]⟩

theorem cellP_succ_eq_right {i : ℕ} {ω : Ω} (h : ¬ T.IsLeft i ω) :
    T.cellP P (i + 1) ω = (T.cellP P i ω).filter fun ω' => ¬ T.IsLeft i ω' := by
  rw [not_isLeft_iff] at h
  ext x
  simp only [mem_filter, mem_cellP, not_isLeft_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : T.key i x = T.key i ω := T.key_eq_of_le (Nat.le_succ i) h2
    exact ⟨⟨h1, h3⟩, by rw [h2, h, h3]⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨h1, by rw [h2, h, h3]⟩

theorem mass_right (i : ℕ) (ω : Ω) :
    T.mass ((T.cellP P i ω).filter fun ω' => ¬ T.IsLeft i ω') =
      T.cmP P i ω - T.mass (T.leftSet P i ω) := by
  unfold cmP mass leftSet
  rw [← sum_filter_add_sum_filter_not (T.cellP P i ω) (fun ω' => T.IsLeft i ω')]
  ring

theorem pP_eq (i : ℕ) (ω : Ω) :
    T.pP P i ω = if T.IsLeft i ω then T.leftP P i ω else 1 - T.leftP P i ω := by
  have hc := T.cmP_pos P i ω
  unfold pP
  split_ifs with h
  · unfold cmP leftP; rw [T.cellP_succ_eq_left P h]; rfl
  · unfold leftP
    rw [show T.cmP P (i + 1) ω = T.cmP P i ω - T.mass (T.leftSet P i ω) by
      unfold cmP; rw [T.cellP_succ_eq_right P h]; exact T.mass_right P i ω]
    field_simp

theorem pP_pos (i : ℕ) (ω : Ω) : 0 < T.pP P i ω :=
  div_pos (T.cmP_pos P (i + 1) ω) (T.cmP_pos P i ω)

theorem pP_le_one (i : ℕ) (ω : Ω) : T.pP P i ω ≤ 1 :=
  (div_le_one (T.cmP_pos P i ω)).2 (T.cmP_anti P (Nat.le_succ i) ω)

theorem infoP_nonneg (i : ℕ) (ω : Ω) : 0 ≤ T.infoP P i ω := by
  unfold infoP
  have := logb_nonpos (by norm_num : (1 : ℝ) < 2) (T.pP_pos P i ω).le (T.pP_le_one P i ω)
  linarith

theorem infoP_eq (i : ℕ) (ω : Ω) :
    T.infoP P i ω = logb 2 (T.cmP P i ω) - logb 2 (T.cmP P (i + 1) ω) := by
  unfold infoP pP
  rw [logb_div (T.cmP_pos P (i + 1) ω).ne' (T.cmP_pos P i ω).ne']
  ring

/-- Telescoping: the information of the first `n` steps is the information of the level-`n`
cell relative to the root. -/
theorem sum_infoP (n : ℕ) (ω : Ω) :
    ∑ i ∈ range n, T.infoP P i ω = logb 2 (T.cmP P 0 ω) - logb 2 (T.cmP P n ω) := by
  simp_rw [T.infoP_eq P]
  exact sum_range_sub' (fun i => logb 2 (T.cmP P i ω)) n

/-- Sum over a conditional cell of a function depending only on the child taken. -/
theorem sum_cellP_ite (i : ℕ) (ω : Ω) (A B : ℝ) :
    ∑ ω' ∈ T.cellP P i ω, T.μ ω' * (if T.IsLeft i ω' then A else B) =
      T.cmP P i ω * (T.leftP P i ω * A + (1 - T.leftP P i ω) * B) := by
  have hc := T.cmP_pos P i ω
  have hr := T.mass_right P i ω
  simp_rw [mul_ite]
  rw [sum_ite, ← sum_mul, ← sum_mul]
  change T.mass (T.leftSet P i ω) * A + T.mass ((T.cellP P i ω).filter
    fun ω' => ¬ T.IsLeft i ω') * B = _
  rw [hr]
  unfold leftP
  field_simp

/-- `infoP` at `ω'` in the cell of `ω` depends only on the child taken. -/
theorem infoP_eq_ite {i : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P i ω) :
    T.infoP P i ω' = if T.IsLeft i ω' then -logb 2 (T.leftP P i ω)
      else -logb 2 (1 - T.leftP P i ω) := by
  unfold infoP
  rw [T.pP_eq P, T.leftP_congr P h]
  split_ifs <;> rfl

/-- The `μ`-weighted information over a conditional cell is the binary entropy (in bits) of
the conditional split. -/
theorem sum_cellP_infoP (i : ℕ) (ω : Ω) :
    ∑ ω' ∈ T.cellP P i ω, T.μ ω' * T.infoP P i ω' =
      T.cmP P i ω * (binEntropy (T.leftP P i ω) / log 2) := by
  rw [show ∑ ω' ∈ T.cellP P i ω, T.μ ω' * T.infoP P i ω' =
      ∑ ω' ∈ T.cellP P i ω, T.μ ω' * (if T.IsLeft i ω' then -logb 2 (T.leftP P i ω)
        else -logb 2 (1 - T.leftP P i ω)) from
    sum_congr rfl fun ω' h => by rw [T.infoP_eq_ite P h]]
  rw [T.sum_cellP_ite P]
  congr 1
  unfold binEntropy logb
  rw [log_inv, log_inv]
  ring

/-- Specialisation of `sum_le_sum_of_fiber` to conditional cells. -/
theorem sum_le_sum_of_cellP (i : ℕ) (h g g' : Ω → ℝ)
    (hh : ∀ ω ω', ω' ∈ T.cellP P i ω → h ω' = h ω) (h0 : ∀ ω, 0 ≤ h ω)
    (hfib : ∀ ω₀, 0 < h ω₀ →
      ∑ ω ∈ T.cellP P i ω₀, T.μ ω * g ω ≤ ∑ ω ∈ T.cellP P i ω₀, T.μ ω * g' ω) :
    ∑ ω, T.μ ω * h ω * g ω ≤ ∑ ω, T.μ ω * h ω * g' ω := by
  refine sum_le_sum_of_fiber (fun ω => (P ω, T.key i ω)) T.μ h g g' ?_ h0 ?_
  · intro ω ω' he
    exact hh ω ω' ((T.mem_cellP P).2 (Prod.ext_iff.1 he))
  · intro ω₀ hp
    convert hfib ω₀ hp using 2 <;> (ext x; simp [cellP, Prod.ext_iff])

/-! ### Unconditional quantities -/

/-- The constant labelling. -/
def triv : Ω → Unit := fun _ => ()

/-- Mass of the level-`i` cell of `ω`. -/
abbrev cm : ℕ → Ω → ℝ := T.cmP triv
/-- Probability of the left child at level `i`. -/
abbrev left : ℕ → Ω → ℝ := T.leftP triv
/-- Probability of the child taken at level `i`. -/
abbrev p : ℕ → Ω → ℝ := T.pP triv
/-- Actual angle information (in bits) of the step at level `i`. -/
abbrev J : ℕ → Ω → ℝ := T.infoP triv

/-- The smaller branch probability of the fork at level `i` on the path of `ω`. -/
def sb (i : ℕ) (ω : Ω) : ℝ := min (T.left i ω) (1 - T.left i ω)

theorem mem_cell {i : ℕ} {ω ω' : Ω} : ω' ∈ T.cellP triv i ω ↔ T.key i ω' = T.key i ω := by
  simp [mem_cellP, triv]

theorem cm_zero (ω : Ω) : T.cm 0 ω = 1 := by
  have : T.cellP triv 0 ω = univ := by
    ext x; simp only [mem_cell, mem_univ, iff_true]; exact T.key_zero x ω
  unfold cm cmP; rw [this]; exact T.mass_univ

theorem sb_congr {i : ℕ} {ω ω' : Ω} (h : T.key i ω' = T.key i ω) : T.sb i ω' = T.sb i ω := by
  simp only [sb, left, T.leftP_congr triv ((T.mem_cell).2 h)]

theorem sb_le_p (i : ℕ) (ω : Ω) : T.sb i ω ≤ T.p i ω := by
  unfold sb; rw [p, T.pP_eq]; split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem p_le_one_sub_sb (i : ℕ) (ω : Ω) : T.p i ω ≤ 1 - T.sb i ω := by
  unfold sb; rw [p, T.pP_eq]; split_ifs
  · have := min_le_right (T.left i ω) (1 - T.left i ω); linarith
  · have := min_le_left (T.left i ω) (1 - T.left i ω); linarith

/-- At a fork whose smaller branch has probability at least `lam < 1`, the actual information
is at least `-log(1-lam)`. -/
theorem J_ge_of_sb {i : ℕ} {ω : Ω} {lam : ℝ} (h : lam ≤ T.sb i ω) :
    -logb 2 (1 - lam) ≤ T.J i ω := by
  unfold J infoP
  have h1 : T.p i ω ≤ 1 - lam := by have := T.p_le_one_sub_sb i ω; linarith
  have h2 := T.pP_pos triv i ω
  have : logb 2 (T.p i ω) ≤ logb 2 (1 - lam) :=
    logb_le_logb_of_le (by norm_num) h2 h1
  linarith

/-- ... and at most `log(1/lam)`. -/
theorem J_le_of_sb {i : ℕ} {ω : Ω} {lam : ℝ} (h : lam ≤ T.sb i ω) (hl : 0 < lam) :
    T.J i ω ≤ -logb 2 lam := by
  unfold J infoP
  have h1 : lam ≤ T.p i ω := le_trans h (T.sb_le_p i ω)
  have : logb 2 lam ≤ logb 2 (T.p i ω) := logb_le_logb_of_le (by norm_num) hl h1
  linarith

/-- `J i` depends only on the level-`(i+1)` key. -/
theorem J_congr {i : ℕ} {ω ω' : Ω} (h : T.key (i + 1) ω' = T.key (i + 1) ω) :
    T.J i ω' = T.J i ω := by
  have hi : T.key i ω' = T.key i ω := T.key_eq_of_le (Nat.le_succ i) h
  simp only [J, infoP, pP, cmP]
  rw [T.cellP_congr triv ((T.mem_cell).2 h), T.cellP_congr triv ((T.mem_cell).2 hi)]

/-- A stopping level: whether `i < τ ω` is determined by the level-`i` key. -/
def IsStop (τ : Ω → ℕ) : Prop := ∀ i ω ω', T.key i ω' = T.key i ω → (i < τ ω' ↔ i < τ ω)

/-- Expectation. -/
def E (f : Ω → ℝ) : ℝ := ∑ ω, T.μ ω * f ω

end FlagTree

end

end Halving.Segments
