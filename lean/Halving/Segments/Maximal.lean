import Halving.Segments.Lemma4_4
import Halving.Segments.Units

/-!
# (4.4) of Proposition 4.5: the maximal inequality for ordinary information

Starting from a level `k`, multiply at each of the next at most `B` ordinary positions by
`1/(2p)`, where `p` is the actual probability of the branch taken.  This is a nonnegative
supermartingale on the slope tree (on an ordinary fork both branches have positive probability,
and the two weights `1/2` sum to one).  Stopping it at the first passage above `2^s` gives
`P(A ∧ passage) ≤ 2^{-s} P(A)` (`max_ineq`).  Consequently the excess of the ordinary information
of at most `B` consecutive ordinary positions over `c` has conditional expectation at most
`2 · 2^{-(c-B)}` (`E_exc_le`, `E_sum_exc_le`).
-/

namespace Halving.Segments

open Finset Real
open scoped Classical

noncomputable section

/-- `x ≤ #{t < N : t < x}` for `0 ≤ x ≤ N`. -/
theorem le_sum_indicator {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : x ≤ N) :
    x ≤ ∑ t ∈ range N, (if (t : ℝ) < x then (1 : ℝ) else 0) := by
  rw [sum_boole]
  have hc : ⌈x⌉₊ ≤ N := Nat.ceil_le.2 hN
  have : (range N).filter (fun t : ℕ => (t : ℝ) < x) = range ⌈x⌉₊ := by
    ext t; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, h⟩; exact Nat.lt_ceil.2 h
    · intro h; exact ⟨lt_of_lt_of_le h hc, Nat.lt_ceil.1 h⟩
  rw [this, card_range]
  exact Nat.le_ceil x

theorem ordCnt_succ (ord : ℕ → Prop) {k i : ℕ} (h : k ≤ i) :
    ordCnt ord k (i + 1) = ordCnt ord k i + if ord i then 1 else 0 := by
  unfold ordCnt
  rw [card_filter, card_filter, sum_Ico_succ_top h]

theorem ordCnt_mono (ord : ℕ → Prop) {k i j : ℕ} (h : i ≤ j) : ordCnt ord k i ≤ ordCnt ord k j :=
  card_le_card (filter_subset_filter _ (Ico_subset_Ico_right h))

namespace FlagTree

variable {Ω : Type*} [Fintype Ω] (T : FlagTree Ω)

/-- On a fork with both branches of positive probability the weights `2^{J-1} = 1/(2p)` average
to one. -/
theorem sum_cell_two_pow (i : ℕ) (ω₀ : Ω) (h0 : 0 < T.leftP triv i ω₀)
    (h1 : T.leftP triv i ω₀ < 1) :
    ∑ ω ∈ T.cellP triv i ω₀, T.μ ω * (2 : ℝ) ^ (T.J i ω - 1) =
      ∑ ω ∈ T.cellP triv i ω₀, T.μ ω * 1 := by
  have hJ : ∀ ω ∈ T.cellP triv i ω₀, (2 : ℝ) ^ (T.J i ω - 1) =
      if T.IsLeft i ω then (2 : ℝ) ^ (-logb 2 (T.leftP triv i ω₀) - 1)
      else (2 : ℝ) ^ (-logb 2 (1 - T.leftP triv i ω₀) - 1) := by
    intro ω hω
    show (2 : ℝ) ^ (T.infoP triv i ω - 1) = _
    rw [T.infoP_eq_ite triv hω]
    split_ifs <;> rfl
  rw [sum_congr rfl fun ω hω => by rw [hJ ω hω], T.sum_cellP_ite triv]
  have key : ∀ r : ℝ, 0 < r → r * (2 : ℝ) ^ (-logb 2 r - 1) = 1 / 2 := by
    intro r hr
    rw [rpow_sub two_pos, rpow_neg two_pos.le, rpow_logb two_pos (by norm_num) hr, rpow_one]
    field_simp
  rw [key _ h0, key _ (by linarith)]
  simp only [mul_one]
  unfold cmP mass
  ring

section Max

variable (τ : Ω → ℕ) (ord : ℕ → Ω → Prop) (k B : ℕ) (s : ℝ)

/-- Number of ordinary positions in `[k, m)` on the path of `ω`. -/
def oc (m : ℕ) (ω : Ω) : ℕ := ordCnt (fun i => ord i ω) k m

/-- Position `i` is one of the first `B` ordinary positions from `k` before `τ`. -/
def Act (i : ℕ) (ω : Ω) : Prop := i < τ ω ∧ ord i ω ∧ oc ord k i ω < B

/-- Logarithm of the weight: `∑ (J - 1)` over the active positions in `[k, m)`. -/
def Lam (m : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Ico k m, if Act τ ord k B i ω then T.J i ω - 1 else 0

/-- The weight has passed `2^s` at some level in `[k, m]`. -/
def Pass (m : ℕ) (ω : Ω) : Prop := ∃ m' ∈ Icc k m, s < T.Lam τ ord k B m' ω

/-- Logarithm of the weight stopped at the first passage. -/
def LamS (m : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Ico k m, if Act τ ord k B i ω ∧ ¬ T.Pass τ ord k B s i ω then T.J i ω - 1 else 0

variable {τ ord}
variable (hτ : T.IsStop τ) (hord : ∀ i ω ω', T.key i ω' = T.key i ω → (ord i ω' ↔ ord i ω))
include hτ hord

theorem oc_congr {m : ℕ} {ω ω' : Ω} (h : T.key m ω' = T.key m ω) {i : ℕ} (hi : i ≤ m) :
    oc ord k i ω' = oc ord k i ω := by
  unfold oc ordCnt
  congr 1
  apply filter_congr
  intro j hj
  exact hord j ω ω' (T.key_eq_of_le (by have := (mem_Ico.1 hj).2; omega) h)

theorem act_congr {m : ℕ} {ω ω' : Ω} (h : T.key m ω' = T.key m ω) {i : ℕ} (hi : i ≤ m) :
    Act τ ord k B i ω' ↔ Act τ ord k B i ω := by
  unfold Act
  rw [hτ i ω ω' (T.key_eq_of_le hi h), hord i ω ω' (T.key_eq_of_le hi h),
    T.oc_congr k hτ hord h hi]

theorem lam_congr {m : ℕ} {ω ω' : Ω} (h : T.key m ω' = T.key m ω) {m' : ℕ} (hm' : m' ≤ m) :
    T.Lam τ ord k B m' ω' = T.Lam τ ord k B m' ω := by
  unfold Lam
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_Ico.1 hi).2
  rw [propext (T.act_congr k B hτ hord h (show i ≤ m by omega)),
    T.J_congr (T.key_eq_of_le (show i + 1 ≤ m by omega) h)]

theorem pass_congr {m : ℕ} {ω ω' : Ω} (h : T.key m ω' = T.key m ω) {i : ℕ} (hi : i ≤ m) :
    T.Pass τ ord k B s i ω' ↔ T.Pass τ ord k B s i ω := by
  unfold Pass
  constructor
  · rintro ⟨m', hm', hlt⟩
    exact ⟨m', hm', by rwa [← T.lam_congr k B hτ hord h (by have := (mem_Icc.1 hm').2; omega)]⟩
  · rintro ⟨m', hm', hlt⟩
    exact ⟨m', hm', by rwa [T.lam_congr k B hτ hord h (by have := (mem_Icc.1 hm').2; omega)]⟩

theorem lamS_congr {m : ℕ} {ω ω' : Ω} (h : T.key m ω' = T.key m ω) :
    T.LamS τ ord k B s m ω' = T.LamS τ ord k B s m ω := by
  unfold LamS
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_Ico.1 hi).2
  rw [propext (T.act_congr k B hτ hord h (show i ≤ m by omega)),
    propext (T.pass_congr k B s hτ hord h (show i ≤ m by omega)),
    T.J_congr (T.key_eq_of_le (show i + 1 ≤ m by omega) h)]

omit hτ hord in
theorem lamS_succ {m : ℕ} (hkm : k ≤ m) (ω : Ω) :
    T.LamS τ ord k B s (m + 1) ω = T.LamS τ ord k B s m ω +
      if Act τ ord k B m ω ∧ ¬ T.Pass τ ord k B s m ω then T.J m ω - 1 else 0 := by
  unfold LamS; rw [sum_Ico_succ_top hkm]

omit hτ hord in
/-- After a passage the stopped logarithm exceeds `s`. -/
theorem lt_lamS_of_pass {m : ℕ} {ω : Ω} (hp : T.Pass τ ord k B s m ω) :
    s < T.LamS τ ord k B s m ω := by
  set S := (Icc k m).filter fun m' => s < T.Lam τ ord k B m' ω with hS
  have hne : S.Nonempty := by
    obtain ⟨m', hm', hlt⟩ := hp; exact ⟨m', mem_filter.2 ⟨hm', hlt⟩⟩
  set m0 := S.min' hne
  have hm0 : m0 ∈ S := S.min'_mem hne
  have hm0' := mem_filter.1 hm0
  have hm0I := mem_Icc.1 hm0'.1
  have hpass : ∀ i ∈ Ico k m, (T.Pass τ ord k B s i ω ↔ m0 ≤ i) := by
    intro i hi
    have hi' := mem_Ico.1 hi
    constructor
    · rintro ⟨m', hm', hlt⟩
      have := S.min'_le m' (mem_filter.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 hm').1, by
        have := (mem_Icc.1 hm').2; omega⟩, hlt⟩)
      have := (mem_Icc.1 hm').2
      omega
    · intro h
      exact ⟨m0, mem_Icc.2 ⟨hm0I.1, h⟩, hm0'.2⟩
  have e : T.LamS τ ord k B s m ω = T.Lam τ ord k B m0 ω := by
    unfold LamS Lam
    rw [show Ico k m0 = (Ico k m).filter (· < m0) by
      ext i; simp only [mem_Ico, mem_filter]; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩]
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    rw [hpass i hi]
    by_cases h1 : m0 ≤ i
    · simp [h1, not_lt.2 h1]
    · have : i < m0 := not_le.1 h1
      simp [h1, this]
  rw [e]
  exact hm0'.2

/-- **Maximal inequality.**  For an event `A` determined by the level-`k` cell,
`P(A ∧ passage by m) ≤ 2^{-s} P(A)`. -/
theorem max_ineq (lam : ℝ) (hlam : 0 < lam) (hordsb : ∀ i ω, ord i ω → lam ≤ T.sb i ω)
    (A : Ω → Prop) [DecidablePred A] (hA : ∀ ω ω', T.key k ω' = T.key k ω → (A ω' ↔ A ω))
    (m : ℕ) (hkm : k ≤ m) :
    ∑ ω, T.μ ω * (if A ω ∧ T.Pass τ ord k B s m ω then 1 else 0) ≤
      (2 : ℝ) ^ (-s) * ∑ ω, T.μ ω * (if A ω then 1 else 0) := by
  -- the stopped weight is a supermartingale
  have super : ∀ m, k ≤ m → ∑ ω, T.μ ω * (if A ω then (2 : ℝ) ^ (T.LamS τ ord k B s m ω) else 0)
      ≤ ∑ ω, T.μ ω * (if A ω then 1 else 0) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      apply le_of_eq; refine sum_congr rfl fun ω _ => ?_
      simp [LamS]
    | succ m hkm ih =>
      refine le_trans ?_ ih
      set C : Ω → Prop := fun ω => Act τ ord k B m ω ∧ ¬ T.Pass τ ord k B s m ω with hC
      have hCc : ∀ ω ω', ω' ∈ T.cellP triv m ω → (C ω' ↔ C ω) := by
        intro ω ω' h
        have hk := (T.mem_cell).1 h
        simp only [hC]
        rw [T.act_congr k B hτ hord hk le_rfl, T.pass_congr k B s hτ hord hk le_rfl]
      have e1 : ∀ ω, T.μ ω * (if A ω then (2 : ℝ) ^ (T.LamS τ ord k B s (m + 1) ω) else 0) =
          T.μ ω * (if A ω then (2 : ℝ) ^ (T.LamS τ ord k B s m ω) else 0) *
            (2 : ℝ) ^ (if C ω then T.J m ω - 1 else 0) := by
        intro ω
        rw [T.lamS_succ k B s hkm ω]
        split_ifs <;> simp [rpow_add two_pos, hC, *] <;> ring
      have e2 : ∀ ω, T.μ ω * (if A ω then (2 : ℝ) ^ (T.LamS τ ord k B s m ω) else 0) =
          T.μ ω * (if A ω then (2 : ℝ) ^ (T.LamS τ ord k B s m ω) else 0) * 1 := by
        intro ω; ring
      rw [sum_congr rfl fun ω _ => e1 ω, sum_congr rfl fun ω _ => e2 ω]
      refine T.sum_le_sum_of_cellP triv m _ _ (fun _ => 1) ?_ ?_ ?_
      · intro ω ω' h
        have hk := (T.mem_cell).1 h
        have hA' := hA ω ω' (T.key_eq_of_le hkm hk)
        by_cases ha : A ω
        · rw [if_pos ha, if_pos (hA'.2 ha), T.lamS_congr k B s hτ hord hk]
        · rw [if_neg ha, if_neg (fun h => ha (hA'.1 h))]
      · intro ω; split_ifs <;> positivity
      · intro ω₀ _
        by_cases hc : C ω₀
        · have hc' : ∀ ω ∈ T.cellP triv m ω₀, (2 : ℝ) ^ (if C ω then T.J m ω - 1 else 0) =
              (2 : ℝ) ^ (T.J m ω - 1) := by
            intro ω hω; rw [if_pos ((hCc ω₀ ω hω).2 hc)]
          rw [sum_congr rfl fun ω hω => by rw [hc' ω hω]]
          have hsb := hordsb m ω₀ hc.1.2.1
          unfold sb at hsb
          have h0 : 0 < T.leftP triv m ω₀ := by
            have := min_le_left (T.left m ω₀) (1 - T.left m ω₀); linarith
          have h1 : T.leftP triv m ω₀ < 1 := by
            have := min_le_right (T.left m ω₀) (1 - T.left m ω₀); linarith
          exact le_of_eq (T.sum_cell_two_pow m ω₀ h0 h1)
        · apply le_of_eq
          refine sum_congr rfl fun ω hω => ?_
          rw [if_neg (fun h => hc ((hCc ω₀ ω hω).1 h)), rpow_zero]
  have h1 := super m hkm
  have h2 : ∑ ω, T.μ ω * (if A ω ∧ T.Pass τ ord k B s m ω then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (-s) * ∑ ω, T.μ ω * (if A ω then (2 : ℝ) ^ (T.LamS τ ord k B s m ω) else 0) := by
    rw [mul_sum]
    refine sum_le_sum fun ω _ => ?_
    by_cases hp : A ω ∧ T.Pass τ ord k B s m ω
    · rw [if_pos hp, if_pos hp.1]
      have := T.lt_lamS_of_pass k B s hp.2
      have h3 : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (T.LamS τ ord k B s m ω) :=
        rpow_le_rpow_of_exponent_le (by norm_num) this.le
      have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (T.LamS τ ord k B s m ω) := by
        rw [rpow_neg two_pos.le]
        calc (1 : ℝ) = ((2 : ℝ) ^ s)⁻¹ * (2 : ℝ) ^ s := (inv_mul_cancel₀ (by positivity)).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      have := (T.μ_pos ω).le
      nlinarith
    · rw [if_neg hp]
      have : 0 ≤ (if A ω then (2 : ℝ) ^ (T.LamS τ ord k B s m ω) else 0) := by
        split_ifs <;> positivity
      have := (T.μ_pos ω).le
      simp only [mul_zero]
      positivity
  calc _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

omit hτ hord in
/-- Along a path, the log-weight at an admissible level `m` is ordinary information minus the
number of ordinary positions. -/
theorem lam_eq {m : ℕ} {ω : Ω} (hkm : k ≤ m) (hm : m ≤ τ ω) (hB : oc ord k m ω ≤ B) :
    T.Lam τ ord k B m ω =
      ordSum (fun i => T.J i ω) (fun i => ord i ω) k m - ordCnt (fun i => ord i ω) k m := by
  unfold Lam ordSum ordCnt
  rw [sum_filter, ← sum_boole, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_Ico.1 hi
  by_cases ho : ord i ω
  · have hact : Act τ ord k B i ω := by
      refine ⟨by omega, ho, ?_⟩
      have h1 := ordCnt_succ (fun i => ord i ω) hi'.1
      have h2 := ordCnt_mono (fun i => ord i ω) (k := k) (show i + 1 ≤ m by omega)
      simp only [ho, if_true] at h1
      unfold oc at hB ⊢
      omega
    simp [hact, ho]
  · have hact : ¬ Act τ ord k B i ω := fun h => ho h.2.1
    simp [hact, ho]

/-- **Excess at one start.**  With `A = {k < τ, k ordinary}`, the expected excess of the
ordinary information of the first at most `B` ordinary positions over `c` is at most
`2 · 2^{-(c-B)} P(A)`. -/
theorem E_exc_le (lam : ℝ) (hlam : 0 < lam) (hordsb : ∀ i ω, ord i ω → lam ≤ T.sb i ω) (c : ℝ) :
    ∑ ω, T.μ ω * (if k < τ ω ∧ ord k ω then
        exc (fun i => T.J i ω) (fun i => ord i ω) (τ ω) B c k else 0) ≤
      2 * (2 : ℝ) ^ (-(c - B)) * ∑ ω, T.μ ω * (if k < τ ω ∧ ord k ω then 1 else 0) := by
  have hA : ∀ ω ω', T.key k ω' = T.key k ω → ((k < τ ω' ∧ ord k ω') ↔ (k < τ ω ∧ ord k ω)) := by
    intro ω ω' h; rw [hτ k ω ω' h, hord k ω ω' h]
  set X : Ω → ℝ := fun ω => exc (fun i => T.J i ω) (fun i => ord i ω) (τ ω) B c k with hXdef
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => exc_nonneg _ _ _ _ _ _
  set Nt := ⌈∑ ω, X ω⌉₊
  have hXN : ∀ ω, X ω ≤ ∑ t ∈ range Nt, (if (t : ℝ) < X ω then (1 : ℝ) else 0) := by
    intro ω
    apply le_sum_indicator (hX0 ω)
    calc X ω ≤ ∑ ω, X ω := single_le_sum (fun ω _ => hX0 ω) (mem_univ ω)
      _ ≤ Nt := Nat.le_ceil _
  set m := max k (univ.sup τ)
  have hkm : k ≤ m := le_max_left _ _
  have hτm : ∀ ω, τ ω ≤ m := fun ω => le_trans (le_sup (mem_univ ω)) (le_max_right _ _)
  -- each level of the excess is a passage
  have hlev : ∀ t : ℕ, ∑ ω, T.μ ω * (if (k < τ ω ∧ ord k ω) ∧ (t : ℝ) < X ω then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (-(c - B)) * (1 / 2) ^ t * ∑ ω, T.μ ω * (if k < τ ω ∧ ord k ω then 1 else 0) := by
    intro t
    have hmax := T.max_ineq k B (c + t - B) hτ hord lam hlam hordsb
      (fun ω => k < τ ω ∧ ord k ω) hA m hkm
    have hsub : ∑ ω, T.μ ω * (if (k < τ ω ∧ ord k ω) ∧ (t : ℝ) < X ω then (1 : ℝ) else 0) ≤
        ∑ ω, T.μ ω * (if (k < τ ω ∧ ord k ω) ∧ T.Pass τ ord k B (c + t - B) m ω then 1 else 0) := by
      refine sum_le_sum fun ω _ => ?_
      by_cases h : (k < τ ω ∧ ord k ω) ∧ (t : ℝ) < X ω
      · obtain ⟨m', hkm', hm', hB', hlt⟩ :=
          exists_of_lt_exc (fun i => T.J i ω) (fun i => ord i ω) (Nat.cast_nonneg t) h.2
        have hpass : T.Pass τ ord k B (c + t - B) m ω := by
          refine ⟨m', mem_Icc.2 ⟨hkm', le_trans hm' (hτm ω)⟩, ?_⟩
          rw [T.lam_eq k B hkm' hm' hB']
          have : (ordCnt (fun i => ord i ω) k m' : ℝ) ≤ B := by exact_mod_cast hB'
          linarith
        rw [if_pos h, if_pos ⟨h.1, hpass⟩]
      · rw [if_neg h]; have := (T.μ_pos ω).le; split_ifs <;> simp [this]
    have e : (2 : ℝ) ^ (-(c + t - B)) = (2 : ℝ) ^ (-(c - B)) * (1 / 2) ^ t := by
      rw [show -(c + t - B) = -(c - B) + -(t : ℝ) by ring, rpow_add two_pos]
      congr 1
      rw [rpow_neg two_pos.le, rpow_natCast, one_div_pow, one_div]
    rw [e] at hmax
    exact hsub.trans hmax
  calc ∑ ω, T.μ ω * (if k < τ ω ∧ ord k ω then X ω else 0)
      ≤ ∑ ω, T.μ ω * (if k < τ ω ∧ ord k ω then ∑ t ∈ range Nt, (if (t : ℝ) < X ω then (1 : ℝ) else 0)
          else 0) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (T.μ_pos ω).le
        split_ifs
        · exact hXN ω
        · exact le_refl 0
    _ = ∑ t ∈ range Nt, ∑ ω, T.μ ω * (if (k < τ ω ∧ ord k ω) ∧ (t : ℝ) < X ω then (1 : ℝ) else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun ω _ => ?_
        rw [← mul_sum]
        congr 1
        split_ifs with h
        · refine sum_congr rfl fun t _ => ?_
          by_cases h' : (t : ℝ) < X ω <;> simp [h, h']
        · symm; apply sum_eq_zero; intro t _; simp [h]
    _ ≤ ∑ t ∈ range Nt, (2 : ℝ) ^ (-(c - B)) * (1 / 2) ^ t *
          ∑ ω, T.μ ω * (if k < τ ω ∧ ord k ω then 1 else 0) := sum_le_sum fun t _ => hlev t
    _ = (2 : ℝ) ^ (-(c - B)) * (∑ ω, T.μ ω * (if k < τ ω ∧ ord k ω then 1 else 0)) *
          ∑ t ∈ range Nt, (1 / 2 : ℝ) ^ t := by
        rw [mul_sum]; refine sum_congr rfl fun t _ => by ring
    _ ≤ (2 : ℝ) ^ (-(c - B)) * (∑ ω, T.μ ω * (if k < τ ω ∧ ord k ω then 1 else 0)) * 2 := by
        apply mul_le_mul_of_nonneg_left (sum_geometric_two_le Nt)
        apply mul_nonneg (by positivity)
        exact sum_nonneg fun ω _ => mul_nonneg (T.μ_pos ω).le (by split_ifs <;> norm_num)
    _ = _ := by ring

/-- **Excess along the whole path.**  Summing over all ordinary starts before `τ`. -/
theorem E_sum_exc_le (lam : ℝ) (hlam : 0 < lam) (hordsb : ∀ i ω, ord i ω → lam ≤ T.sb i ω)
    (B : ℕ) (c : ℝ) :
    T.E (fun ω => ∑ k ∈ range (τ ω), if ord k ω then
        exc (fun i => T.J i ω) (fun i => ord i ω) (τ ω) B c k else 0) ≤
      2 * (2 : ℝ) ^ (-(c - B)) *
        T.E (fun ω => ∑ k ∈ range (τ ω), if ord k ω then (1 : ℝ) else 0) := by
  have hN : ∀ ω, τ ω ≤ univ.sup τ := fun ω => le_sup (mem_univ ω)
  rw [T.E_path_eq τ _ hN, T.E_path_eq τ _ hN, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have := T.E_exc_le k B hτ hord lam hlam hordsb c
  simp only [← ite_and]
  exact this

end Max

end FlagTree

end

end Halving.Segments
