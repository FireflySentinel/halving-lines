module

public import Mathlib

/-!
# Lemma 2.6 of the paper: information near cell boundaries, estimate (2.6)

Shifted dyadic grids on `ℝ^k` (`k = 1` for slopes, `k = 2` for the point plane), normalised by
the root widths of the axes: in coordinate `c` the level-`j` cells are
`[ω c + n / 2^j, ω c + (n + 1) / 2^j)`, `n : ℤ`, where `ω` is the random shift.  Level `0` is the
root level (width `1` after normalisation).

The law `ν` of the shift is only assumed to satisfy `ShiftSpread ν K`: in each coordinate and at
each level, the probability that a grid line passes within `t` of a fixed point is at most
`K * 2^j * t`.  This is the statement that the boundary positions modulo the cell width are
uniform, or have density at most a constant times the uniform density.  (For the uniform shift
`K = 2`; `shiftSpread_unif` proves it with `K = 6` for the uniform law on `[0,1)^k`.)

The probability `σ` enters only through the masses of sets.  The pointwise statements take any
monotone set function with values in `[0, 1]`; the statements for a probability measure (with the
expectation over the sample `z ∼ σ`) follow, `eq2_6_measure` and `eq2_6_untrunc_measure`.

* `eq2_6`: at the levels `j` whose parent cell has `σ(Q_j(z)) ≥ 2^{-D}` and at which `z` lies within
  `κ` parent widths of a boundary of the parent cell `Q_j(z)` or of the child cell `Q_{j+1}(z)`,
  the information `log₂ (σ(Q_j(z)) / σ(Q_{j+1}(z)))` truncated at `C D` has expected total at most
  `C₅ κ (1 + log₂(1/κ)) (1 + C) D` with `C₅ = 6 k K`.
* `eq2_6_untrunc`: without truncation and without the restriction `σ(Q_j(z)) ≥ 2^{-D}`, the same
  bound with `(1 + C) D` replaced by an upper bound `D₀` of the information `-log₂ σ{z}` of the atom.
  This is stated for every dimension; the one-dimensional case is `k = 1`.
-/

@[expose] public section

namespace Halving
namespace Boundary

open MeasureTheory Set

variable {k : ℕ}

/-! ## Grids, cells and boundaries -/

/-- Index, in coordinate `c`, of the level-`j` cell of the grid shifted by `ω` containing `z`. -/
noncomputable def cellIdx (ω : Fin k → ℝ) (j : ℕ) (z : Fin k → ℝ) (c : Fin k) : ℤ :=
  ⌊(z c - ω c) * 2 ^ j⌋

/-- The level-`j` cell `Q_j(z)` of the grid shifted by `ω`. -/
def cell (ω : Fin k → ℝ) (j : ℕ) (z : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {y | ∀ c, cellIdx ω j y c = cellIdx ω j z c}

/-- Lower endpoint, in coordinate `c`, of the level-`j` cell containing `z`; the upper endpoint is
`lo ω j z c + 1 / 2 ^ j`. -/
noncomputable def lo (ω : Fin k → ℝ) (j : ℕ) (z : Fin k → ℝ) (c : Fin k) : ℝ :=
  ω c + cellIdx ω j z c / 2 ^ j

/-- `z` lies within `r` of the boundary of its level-`i` cell. -/
def NearCellBdry (ω : Fin k → ℝ) (i : ℕ) (z : Fin k → ℝ) (r : ℝ) : Prop :=
  ∃ c, z c - lo ω i z c ≤ r ∨ lo ω i z c + 1 / 2 ^ i - z c ≤ r

/-- At level `j`, `z` lies within `κ` times the parent width `2^{-j}` of a boundary of the parent
cell `Q_j(z)` or of the child cell `Q_{j+1}(z)`. -/
def NearBdry (κ : ℝ) (ω : Fin k → ℝ) (j : ℕ) (z : Fin k → ℝ) : Prop :=
  NearCellBdry ω j z (κ / 2 ^ j) ∨ NearCellBdry ω (j + 1) z (κ / 2 ^ j)

/-- Some coordinate of `z` lies within `r` of a level-`j` grid point. -/
def NearGrid (ω z : Fin k → ℝ) (j : ℕ) (r : ℝ) : Prop :=
  ∃ c : Fin k, ∃ n : ℤ, |z c - (ω c + n / 2 ^ j)| ≤ r

/-- The closed sup-ball of radius `r` about `z`. -/
def box (z : Fin k → ℝ) (r : ℝ) : Set (Fin k → ℝ) := {y | ∀ c, |y c - z c| ≤ r}

/-- The shift law: in every coordinate `c` and at every level `j`, the probability that a grid
line passes within `t` of a point `a` is at most `K * 2^j * t`. -/
def ShiftSpread (ν : Measure (Fin k → ℝ)) (K : ℝ) : Prop :=
  ∀ (c : Fin k) (j : ℕ) (a t : ℝ), 0 ≤ t →
    ν {ω | ∃ n : ℤ, |a - (ω c + n / 2 ^ j)| ≤ t} ≤ ENNReal.ofReal (K * 2 ^ j * t)

/-! ## The information terms -/

open Classical in
/-- The single-level information `log₂ (σ(Q_j(z)) / σ(Q_{j+1}(z)))`, truncated at `C D`
(an empty child counts as infinite information, hence as `C D`). -/
noncomputable def truncInfo (σ : Set (Fin k → ℝ) → ℝ) (C D : ℝ) (ω z : Fin k → ℝ) (j : ℕ) : ℝ :=
  if σ (cell ω (j + 1) z) = 0 then C * D
  else min (Real.logb 2 (σ (cell ω j z) / σ (cell ω (j + 1) z))) (C * D)

open Classical in
/-- The term of (2.6) at level `j`: the truncated information, counted only when the parent cell
has mass `≥ 2^{-D}` and `z` is within `κ` parent widths of a parent or child boundary. -/
noncomputable def countedTrunc (σ : Set (Fin k → ℝ) → ℝ) (C D κ : ℝ) (ω z : Fin k → ℝ)
    (j : ℕ) : ℝ :=
  if (2 : ℝ) ^ (-D) ≤ σ (cell ω j z) ∧ NearBdry κ ω j z then truncInfo σ C D ω z j else 0

open Classical in
/-- The untruncated term: the information at level `j`, counted when `z` is within `κ` parent
widths of a parent or child boundary. -/
noncomputable def countedFull (σ : Set (Fin k → ℝ) → ℝ) (κ : ℝ) (ω z : Fin k → ℝ) (j : ℕ) : ℝ :=
  if NearBdry κ ω j z then Real.logb 2 (σ (cell ω j z) / σ (cell ω (j + 1) z)) else 0

/-! ## Elementary facts about cells -/

lemma lo_le_and_lt (ω z : Fin k → ℝ) (j : ℕ) (c : Fin k) :
    lo ω j z c ≤ z c ∧ z c < lo ω j z c + 1 / 2 ^ j := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have h1 := Int.floor_le ((z c - ω c) * 2 ^ j)
  have h2 := Int.lt_floor_add_one ((z c - ω c) * 2 ^ j)
  unfold lo cellIdx
  constructor
  · have : (⌊(z c - ω c) * 2 ^ j⌋ : ℝ) / 2 ^ j ≤ z c - ω c := by
      rw [div_le_iff₀ hp]; exact h1
    linarith
  · have : z c - ω c < ((⌊(z c - ω c) * 2 ^ j⌋ : ℝ) + 1) / 2 ^ j := by
      rw [lt_div_iff₀ hp]; exact h2
    rw [add_div] at this
    linarith

lemma mem_cell_self (ω z : Fin k → ℝ) (j : ℕ) : z ∈ cell ω j z := fun _ => rfl

lemma box_mono (z : Fin k → ℝ) {r r' : ℝ} (h : r ≤ r') : box z r ⊆ box z r' :=
  fun _ hy c => (hy c).trans h

lemma cell_subset_box (ω z : Fin k → ℝ) (j : ℕ) : cell ω j z ⊆ box z (1 / 2 ^ j) := by
  intro y hy c
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have hyc := hy c
  unfold cellIdx at hyc
  have h1 := Int.floor_le ((y c - ω c) * 2 ^ j)
  have h2 := Int.lt_floor_add_one ((y c - ω c) * 2 ^ j)
  have h3 := Int.floor_le ((z c - ω c) * 2 ^ j)
  have h4 := Int.lt_floor_add_one ((z c - ω c) * 2 ^ j)
  rw [hyc] at h1 h2
  have e : (y c - z c) * 2 ^ j = (y c - ω c) * 2 ^ j - (z c - ω c) * 2 ^ j := by ring
  have h5 : |(y c - z c) * 2 ^ j| < 1 := by
    rw [abs_lt, e]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hp] at h5
  rw [le_div_iff₀ hp]; exact h5.le

/-- If every level-`j` grid point is farther than `ρ` from `z` in every coordinate, the closed
sup-ball of radius `ρ` about `z` lies in the level-`j` cell of `z`. -/
lemma box_subset_cell {ω z : Fin k → ℝ} {j : ℕ} {ρ : ℝ}
    (h : ∀ c (n : ℤ), ρ < |z c - (ω c + n / 2 ^ j)|) : box z ρ ⊆ cell ω j z := by
  intro y hy c
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  obtain ⟨hlo, hhi⟩ := lo_le_and_lt ω z j c
  have hlo' : lo ω j z c = ω c + (cellIdx ω j z c : ℝ) / 2 ^ j := rfl
  have e1 := h c (cellIdx ω j z c)
  have e2 := h c (cellIdx ω j z c + 1)
  rw [← hlo', abs_of_nonneg (by linarith)] at e1
  have e3 : ω c + ((cellIdx ω j z c + 1 : ℤ) : ℝ) / 2 ^ j = lo ω j z c + 1 / 2 ^ j := by
    rw [hlo']; push_cast; ring
  rw [e3, abs_of_neg (by linarith)] at e2
  have hyc := hy c
  rw [abs_le] at hyc
  have hy1 : ω c + (cellIdx ω j z c : ℝ) / 2 ^ j < y c := by rw [← hlo']; linarith [hyc.1]
  have hy2 : y c < ω c + (cellIdx ω j z c : ℝ) / 2 ^ j + 1 / 2 ^ j := by
    rw [← hlo']; linarith [hyc.2]
  show ⌊(y c - ω c) * 2 ^ j⌋ = cellIdx ω j z c
  rw [Int.floor_eq_iff]
  constructor
  · have : (cellIdx ω j z c : ℝ) / 2 ^ j ≤ y c - ω c := by linarith
    rwa [div_le_iff₀ hp] at this
  · have : y c - ω c < ((cellIdx ω j z c : ℝ) + 1) / 2 ^ j := by rw [add_div]; linarith
    rwa [lt_div_iff₀ hp] at this

/-- Every endpoint of the parent or child cell is a level-`(j+1)` grid point. -/
lemma nearGrid_of_nearBdry {κ : ℝ} {ω z : Fin k → ℝ} {j : ℕ} (h : NearBdry κ ω j z) :
    NearGrid ω z (j + 1) (κ / 2 ^ j) := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨hlo, hhi⟩ := lo_le_and_lt ω z j c
    have hlo' : lo ω j z c = ω c + (cellIdx ω j z c : ℝ) / 2 ^ j := rfl
    rcases hc with hc | hc
    · refine ⟨c, 2 * cellIdx ω j z c, ?_⟩
      have e : ω c + ((2 * cellIdx ω j z c : ℤ) : ℝ) / 2 ^ (j + 1) = lo ω j z c := by
        rw [hlo', pow_succ]; push_cast; field_simp
      rw [e, abs_of_nonneg (by linarith)]; exact hc
    · refine ⟨c, 2 * cellIdx ω j z c + 2, ?_⟩
      have e : ω c + ((2 * cellIdx ω j z c + 2 : ℤ) : ℝ) / 2 ^ (j + 1) =
          lo ω j z c + 1 / 2 ^ j := by
        rw [hlo', pow_succ]; push_cast; field_simp; ring
      rw [e, abs_of_neg (by linarith)]; linarith
  · obtain ⟨hlo, hhi⟩ := lo_le_and_lt ω z (j + 1) c
    have hlo' : lo ω (j + 1) z c = ω c + (cellIdx ω (j + 1) z c : ℝ) / 2 ^ (j + 1) := rfl
    rcases hc with hc | hc
    · refine ⟨c, cellIdx ω (j + 1) z c, ?_⟩
      rw [← hlo', abs_of_nonneg (by linarith)]; exact hc
    · refine ⟨c, cellIdx ω (j + 1) z c + 1, ?_⟩
      have e : ω c + ((cellIdx ω (j + 1) z c + 1 : ℤ) : ℝ) / 2 ^ (j + 1) =
          lo ω (j + 1) z c + 1 / 2 ^ (j + 1) := by
        rw [hlo']; push_cast; ring
      rw [e, abs_of_neg (by linarith)]; linarith

/-! ## Shifts avoiding `z`, and the measure of the boundary events -/

/-- Shifts for which no grid point of any level has a coordinate equal to that of `z`. -/
def Good (z : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {ω | ∀ (i : ℕ) (c : Fin k) (n : ℤ), z c ≠ ω c + n / 2 ^ i}

lemma ae_good {ν : Measure (Fin k → ℝ)} {K : ℝ} (hν : ShiftSpread ν K) (z : Fin k → ℝ) :
    ∀ᵐ ω ∂ν, ω ∈ Good z := by
  rw [ae_iff]
  have hsub : {ω | ¬ ω ∈ Good z} ⊆
      ⋃ (i : ℕ), ⋃ (c : Fin k), {ω | ∃ n : ℤ, |z c - (ω c + n / 2 ^ i)| ≤ 0} := by
    intro ω hω
    simp only [Good, mem_ofPred_eq, not_forall, not_not] at hω
    obtain ⟨i, c, n, h⟩ := hω
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨i, c, n, by rw [h, sub_self, abs_zero]⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun c => ?_)
  have := hν c i (z c) 0 le_rfl
  rw [mul_zero, ENNReal.ofReal_zero] at this
  exact le_antisymm this zero_le

/-- For a good shift and a level `i` there is a dyadic separation between `z` and the grid. -/
lemma exists_sep {ω z : Fin k → ℝ} (hω : ω ∈ Good z) (i : ℕ) :
    ∃ m : ℕ, ∀ c (n : ℤ), 1 / (2 : ℝ) ^ m < |z c - (ω c + n / 2 ^ i)| := by
  have hp : (0 : ℝ) < 2 ^ i := by positivity
  have hc : ∀ c, ∃ m : ℕ, ∀ n : ℤ, (1 / 2 : ℝ) ^ m < |z c - (ω c + n / 2 ^ i)| := by
    intro c
    obtain ⟨hlo, hhi⟩ := lo_le_and_lt ω z i c
    have hlo' : lo ω i z c = ω c + (cellIdx ω i z c : ℝ) / 2 ^ i := rfl
    have e1 : 0 < z c - lo ω i z c := by
      rcases hlo.lt_or_eq with h | h
      · linarith
      · exact absurd (h.symm.trans hlo') (hω i c _)
    have e2 : 0 < lo ω i z c + 1 / 2 ^ i - z c := by linarith
    have hd : 0 < min (z c - lo ω i z c) (lo ω i z c + 1 / 2 ^ i - z c) := lt_min e1 e2
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨m, fun n => lt_of_lt_of_le hm ?_⟩
    have hm1 := min_le_left (z c - lo ω i z c) (lo ω i z c + 1 / 2 ^ i - z c)
    have hm2 := min_le_right (z c - lo ω i z c) (lo ω i z c + 1 / 2 ^ i - z c)
    rcases le_or_gt n (cellIdx ω i z c) with hn | hn
    · have : (n : ℝ) / 2 ^ i ≤ (cellIdx ω i z c : ℝ) / 2 ^ i :=
        div_le_div_of_nonneg_right (by exact_mod_cast hn) hp.le
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hn' : (cellIdx ω i z c : ℝ) + 1 ≤ n := by exact_mod_cast hn
      have : ((cellIdx ω i z c : ℝ) + 1) / 2 ^ i ≤ n / 2 ^ i :=
        div_le_div_of_nonneg_right hn' hp.le
      rw [add_div] at this
      rw [abs_of_neg (by linarith)]
      linarith
  choose m hm using hc
  refine ⟨Finset.univ.sup m, fun c n => lt_of_le_of_lt ?_ (hm c n)⟩
  rw [← one_div_pow]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.le_sup (Finset.mem_univ c))

lemma measure_nearGrid_le {ν : Measure (Fin k → ℝ)} {K : ℝ} (hν : ShiftSpread ν K)
    (z : Fin k → ℝ) (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ν {ω | NearGrid ω z j r} ≤ ENNReal.ofReal (k * (K * 2 ^ j * r)) := by
  have : {ω | NearGrid ω z j r} = ⋃ c, {ω | ∃ n : ℤ, |z c - (ω c + n / 2 ^ j)| ≤ r} := by
    ext ω; simp [NearGrid]
  rw [this]
  refine (measure_iUnion_fintype_le ν _).trans ?_
  refine (Finset.sum_le_sum fun c _ => hν c j (z c) r hr).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (p := (k : ℝ)) (Nat.cast_nonneg k), ENNReal.ofReal_natCast]

/-- The boundary event at level `j`, together with the event that the ball about `z` must be
shrunk to radius `2^{-i}` to fit into the child cell. -/
def Ev (κ : ℝ) (z : Fin k → ℝ) (j i : ℕ) : Set (Fin k → ℝ) :=
  {ω | NearGrid ω z (j + 1) (κ / 2 ^ j) ∧ (i = j ∨ NearGrid ω z (j + 1) (1 / 2 ^ i))}

lemma measure_Ev_le {ν : Measure (Fin k → ℝ)} {K : ℝ} (hK : 0 ≤ K) (hν : ShiftSpread ν K)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (z : Fin k → ℝ) {j i : ℕ} (hji : j ≤ i) :
    ν (Ev κ z j i) ≤ ENNReal.ofReal (2 * k * K) * ENNReal.ofReal (min κ (1 / 2 ^ (i - j))) := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  rw [← ENNReal.ofReal_mul (by positivity)]
  have h1 : ν (Ev κ z j i) ≤ ENNReal.ofReal (2 * k * K * κ) := by
    refine (measure_mono fun ω hω => hω.1).trans ?_
    refine (measure_nearGrid_le hν z (j + 1) (by positivity)).trans (le_of_eq ?_)
    congr 1; rw [pow_succ]; field_simp
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
  rw [Nat.add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rw [pow_zero, div_one, min_eq_left hκ1]; simpa using h1
  have h2 : ν (Ev κ z j (j + d)) ≤ ENNReal.ofReal (2 * k * K * (1 / 2 ^ d)) := by
    have hsub : Ev κ z j (j + d) ⊆ {ω | NearGrid ω z (j + 1) (1 / 2 ^ (j + d))} := by
      intro ω hω
      rcases hω.2 with h | h
      · omega
      · exact h
    refine (measure_mono hsub).trans ?_
    refine (measure_nearGrid_le hν z (j + 1) (by positivity)).trans (le_of_eq ?_)
    congr 1; rw [pow_succ, pow_add]; field_simp
  rcases le_total κ (1 / 2 ^ d) with h | h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; exact h2

/-! ## Truncated ball masses and their dyadic drops -/

/-- Mass of the closed sup-ball of radius `r` about `z`, truncated from below at `ε`. -/
noncomputable def Mb (σ : Set (Fin k → ℝ) → ℝ) (ε : ℝ) (z : Fin k → ℝ) (r : ℝ) : ℝ :=
  max (σ (box z r)) ε

/-- The drop of `log₂ Mb` from radius `2^{-i}` to radius `2^{-(i+1)}`; it does not depend on the
shift. -/
noncomputable def drop (σ : Set (Fin k → ℝ) → ℝ) (ε : ℝ) (z : Fin k → ℝ) (i : ℕ) : ℝ :=
  Real.logb 2 (Mb σ ε z (1 / 2 ^ i)) - Real.logb 2 (Mb σ ε z (1 / 2 ^ (i + 1)))

variable {σ : Set (Fin k → ℝ) → ℝ} {ε : ℝ}

lemma Mb_pos (hε : 0 < ε) (z : Fin k → ℝ) (r : ℝ) : 0 < Mb σ ε z r :=
  lt_max_of_lt_right hε

lemma Mb_mono (hσ : Monotone σ) (z : Fin k → ℝ) {r r' : ℝ} (h : r ≤ r') :
    Mb σ ε z r ≤ Mb σ ε z r' :=
  max_le_max (hσ (box_mono z h)) le_rfl

lemma drop_nonneg (hσ : Monotone σ) (hε : 0 < ε) (z : Fin k → ℝ) (i : ℕ) :
    0 ≤ drop σ ε z i := by
  unfold drop
  have h : (1 : ℝ) / 2 ^ (i + 1) ≤ 1 / 2 ^ i :=
    one_div_pow_le_one_div_pow_of_le (by norm_num) (by omega)
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Mb_pos hε z _) (Mb_mono hσ z h)
  linarith

lemma sum_drop (σ : Set (Fin k → ℝ) → ℝ) (ε : ℝ) (z : Fin k → ℝ) (j m : ℕ) :
    ∑ i ∈ Finset.Ico j (j + m), drop σ ε z i =
      Real.logb 2 (Mb σ ε z (1 / 2 ^ j)) - Real.logb 2 (Mb σ ε z (1 / 2 ^ (j + m))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    unfold drop; ring

lemma tsum_drop_le (hσ : Monotone σ) (hσ1 : σ univ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (z : Fin k → ℝ) :
    ∑' i, ENNReal.ofReal (drop σ ε z i) ≤ ENNReal.ofReal (-Real.logb 2 ε) := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => drop_nonneg hσ hε0 z i]
  apply ENNReal.ofReal_le_ofReal
  have := sum_drop σ ε z 0 n
  rw [zero_add, ← Finset.range_eq_Ico] at this
  rw [this]
  have h1 : Real.logb 2 (Mb σ ε z (1 / 2 ^ 0)) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (Mb_pos hε0 z _).le
      (max_le ((hσ (subset_univ _)).trans hσ1) hε1)
  have h2 : Real.logb 2 ε ≤ Real.logb 2 (Mb σ ε z (1 / 2 ^ n)) :=
    Real.logb_le_logb_of_le (by norm_num) hε0 (le_max_right _ _)
  linarith

/-- `∑_l min(κ, 2^{-l}) ≤ 3 κ (1 + log₂(1/κ))`. -/
lemma tsum_min_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∑' l : ℕ, ENNReal.ofReal (min κ (1 / 2 ^ l)) ≤
      ENNReal.ofReal (3 * κ * (1 + Real.logb 2 (1 / κ))) := by
  set w : ℕ → ℝ := fun l => min κ (1 / 2 ^ l) with hw
  have hw0 : ∀ l, 0 ≤ w l := fun l => le_min hκ0.le (by positivity)
  have hwle : ∀ l, w l ≤ (1 / 2 : ℝ) ^ l := fun l => by
    rw [one_div_pow]; exact min_le_right _ _
  have hws : Summable w := Summable.of_nonneg_of_le hw0 hwle summable_geometric_two
  show ∑' l, ENNReal.ofReal (w l) ≤ _
  rw [← ENNReal.ofReal_tsum_of_nonneg hw0 hws]
  apply ENNReal.ofReal_le_ofReal
  set L := Real.logb 2 (1 / κ) with hL_def
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hκ0]; linarith)
  set N := ⌈L⌉₊ with hN_def
  have hN1 : (N : ℝ) < L + 1 := Nat.ceil_lt_add_one hL
  have hN2 : L ≤ N := Nat.le_ceil L
  have h2N : (1 / 2 : ℝ) ^ N ≤ κ := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hN2
    rw [hL_def, Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      Real.rpow_natCast] at h
    rw [one_div_pow, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hκ0] at h; linarith
  rw [← hws.sum_add_tsum_nat_add N]
  have hA : ∑ l ∈ Finset.range N, w l ≤ N * κ := by
    calc ∑ l ∈ Finset.range N, w l ≤ ∑ _l ∈ Finset.range N, κ :=
          Finset.sum_le_sum fun l _ => min_le_left _ _
      _ = N * κ := by simp
  have hB : ∑' l, w (l + N) ≤ 2 * κ := by
    have hg : Summable fun l : ℕ => (1 / 2 : ℝ) ^ N * (1 / 2) ^ l :=
      summable_geometric_two.mul_left _
    calc ∑' l, w (l + N) ≤ ∑' l : ℕ, (1 / 2 : ℝ) ^ N * (1 / 2) ^ l := by
          refine Summable.tsum_le_tsum (fun l => (hwle _).trans (le_of_eq ?_))
            (hws.comp_injective (add_left_injective N)) hg
          rw [pow_add, mul_comm]
      _ = (1 / 2) ^ N * 2 := by rw [tsum_mul_left, tsum_geometric_two]
      _ ≤ 2 * κ := by linarith
  have h1 : (N : ℝ) * κ ≤ (L + 1) * κ := mul_le_mul_of_nonneg_right hN1.le hκ0.le
  nlinarith [mul_nonneg hL hκ0.le]

/-! ## The main estimate in abstract form -/

/-- Pointwise bound for a good shift: the level-`j` term is bounded by the drops `drop i`,
`i ≥ j`, each counted on the event `Ev κ z j i` (enlarged to a measurable hull). -/
lemma term_le_tsum {ν : Measure (Fin k → ℝ)} {κ : ℝ} {z : Fin k → ℝ}
    (f : (Fin k → ℝ) → ℕ → ℝ)
    (hnear : ∀ ω j, 0 < f ω j → NearGrid ω z (j + 1) (κ / 2 ^ j))
    (hdrop : ∀ ω j ρ, 0 < ρ → box z ρ ⊆ cell ω (j + 1) z → 0 < f ω j →
      f ω j ≤ Real.logb 2 (Mb σ ε z (1 / 2 ^ j)) - Real.logb 2 (Mb σ ε z ρ))
    (hσ : Monotone σ) (hε : 0 < ε) {ω : Fin k → ℝ} (hω : ω ∈ Good z) (j : ℕ) :
    ENNReal.ofReal (f ω j) ≤ ∑' i, (toMeasurable ν (Ev κ z j i)).indicator
      (fun _ => if j ≤ i then ENNReal.ofReal (drop σ ε z i) else 0) ω := by
  classical
  rcases le_or_gt (f ω j) 0 with hf | hf
  · rw [ENNReal.ofReal_of_nonpos hf]; exact zero_le
  have H : ∃ l : ℕ, ∀ c (n : ℤ), 1 / (2 : ℝ) ^ (j + l + 1) < |z c - (ω c + n / 2 ^ (j + 1))| := by
    obtain ⟨m, hm⟩ := exists_sep hω (j + 1)
    exact ⟨m, fun c n => lt_of_le_of_lt
      (one_div_pow_le_one_div_pow_of_le (by norm_num) (by omega)) (hm c n)⟩
  have hlspec := Nat.find_spec H
  have hρ : (0 : ℝ) < 1 / 2 ^ (j + Nat.find H + 1) := by positivity
  have hfb := hdrop ω j _ hρ (box_subset_cell hlspec) hf
  have hsum := sum_drop σ ε z j (Nat.find H + 1)
  rw [← add_assoc] at hsum
  calc ENNReal.ofReal (f ω j)
      ≤ ENNReal.ofReal (∑ i ∈ Finset.Ico j (j + Nat.find H + 1), drop σ ε z i) :=
        ENNReal.ofReal_le_ofReal (hfb.trans hsum.symm.le)
    _ = ∑ i ∈ Finset.Ico j (j + Nat.find H + 1), ENNReal.ofReal (drop σ ε z i) :=
        ENNReal.ofReal_sum_of_nonneg fun i _ => drop_nonneg hσ hε z i
    _ = ∑ i ∈ Finset.Ico j (j + Nat.find H + 1), (toMeasurable ν (Ev κ z j i)).indicator
          (fun _ => if j ≤ i then ENNReal.ofReal (drop σ ε z i) else 0) ω := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        have hmem : ω ∈ Ev κ z j i := by
          refine ⟨hnear ω j hf, ?_⟩
          rcases eq_or_lt_of_le hi.1 with h | h
          · exact Or.inl h.symm
          · right
            have hl1 : Nat.find H - 1 < Nat.find H := by omega
            have := Nat.find_min H hl1
            push Not at this
            obtain ⟨c, n, hcn⟩ := this
            exact ⟨c, n, hcn.trans
              (one_div_pow_le_one_div_pow_of_le (by norm_num) (by omega))⟩
        rw [indicator_of_mem (subset_toMeasurable ν _ hmem), ite_eq_left hi.1]
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- **Abstract form of (2.6).**  Let `f ω j` be a level-`j` quantity that is positive only when `z`
is within `κ 2^{-j}` of a level-`(j+1)` grid point, and that is bounded by the drop of
`log₂ Mb` from radius `2^{-j}` to any radius `ρ` whose ball fits into the child cell.  Then its
expected total over the shift is at most `6 k K κ (1 + log₂(1/κ)) log₂(1/ε)`. -/
theorem core_bound (hσ : Monotone σ) (hσ1 : σ univ ≤ 1)
    {ν : Measure (Fin k → ℝ)} {K : ℝ} (hK : 0 ≤ K) (hν : ShiftSpread ν K)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (z : Fin k → ℝ)
    (f : (Fin k → ℝ) → ℕ → ℝ)
    (hnear : ∀ ω j, 0 < f ω j → NearGrid ω z (j + 1) (κ / 2 ^ j))
    (hdrop : ∀ ω j ρ, 0 < ρ → box z ρ ⊆ cell ω (j + 1) z → 0 < f ω j →
      f ω j ≤ Real.logb 2 (Mb σ ε z (1 / 2 ^ j)) - Real.logb 2 (Mb σ ε z ρ)) :
    ∫⁻ ω, ∑' j, ENNReal.ofReal (f ω j) ∂ν ≤
      ENNReal.ofReal (6 * k * K * κ * (1 + Real.logb 2 (1 / κ)) * (-Real.logb 2 ε)) := by
  classical
  set g : ℕ → ℕ → (Fin k → ℝ) → ENNReal := fun j i => (toMeasurable ν (Ev κ z j i)).indicator
      (fun _ => if j ≤ i then ENNReal.ofReal (drop σ ε z i) else 0) with hg
  have hgm : ∀ j i, Measurable (g j i) := fun j i =>
    measurable_const.indicator (measurableSet_toMeasurable ν _)
  have step : ∀ᵐ ω ∂ν, ∑' j, ENNReal.ofReal (f ω j) ≤ ∑' j, ∑' i, g j i ω := by
    filter_upwards [ae_good hν z] with ω hω
    exact ENNReal.tsum_le_tsum fun j => term_le_tsum f hnear hdrop hσ hε0 hω j
  have hint : ∫⁻ ω, ∑' j, ∑' i, g j i ω ∂ν =
      ∑' j, ∑' i, (if j ≤ i then ENNReal.ofReal (drop σ ε z i) else 0) * ν (Ev κ z j i) := by
    rw [lintegral_tsum fun j => (Measurable.tsum fun i => hgm j i).aemeasurable]
    congr 1; funext j
    rw [lintegral_tsum fun i => (hgm j i).aemeasurable]
    congr 1; funext i
    rw [hg, lintegral_indicator_const (measurableSet_toMeasurable ν _), measure_toMeasurable]
  set B : ENNReal := ENNReal.ofReal (2 * k * K) with hB
  set w : ℕ → ENNReal := fun l => ENNReal.ofReal (min κ (1 / 2 ^ l)) with hw
  have hterm : ∀ j i, (if j ≤ i then ENNReal.ofReal (drop σ ε z i) else 0) * ν (Ev κ z j i)
      ≤ ENNReal.ofReal (drop σ ε z i) * (if j ≤ i then B * w (i - j) else 0) := by
    intro j i
    by_cases h : j ≤ i
    · rw [ite_eq_left h, ite_eq_left h]
      gcongr
      exact measure_Ev_le hK hν hκ0 hκ1 z h
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]; exact zero_le
  have hinner : ∀ i, ∑' j, (if j ≤ i then B * w (i - j) else 0) ≤ B * ∑' l, w l := by
    intro i
    have h1 : ∑' j, (if j ≤ i then B * w (i - j) else 0) =
        ∑ j ∈ Finset.range (i + 1), (if j ≤ i then B * w (i - j) else 0) := by
      apply tsum_eq_sum
      intro j hj
      rw [Finset.mem_range] at hj
      exact ite_eq_right (by omega)
    have h2 : ∑ j ∈ Finset.range (i + 1), (if j ≤ i then B * w (i - j) else 0) =
        B * ∑ j ∈ Finset.range (i + 1), w (i + 1 - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [ite_eq_left (by omega : j ≤ i), Nat.add_sub_cancel]
    rw [h1, h2, Finset.sum_range_reflect w (i + 1)]
    gcongr
    exact ENNReal.sum_le_tsum _
  calc ∫⁻ ω, ∑' j, ENNReal.ofReal (f ω j) ∂ν ≤ ∫⁻ ω, ∑' j, ∑' i, g j i ω ∂ν :=
        lintegral_mono_ae step
    _ = ∑' j, ∑' i, (if j ≤ i then ENNReal.ofReal (drop σ ε z i) else 0) * ν (Ev κ z j i) :=
        hint
    _ ≤ ∑' j, ∑' i, ENNReal.ofReal (drop σ ε z i) * (if j ≤ i then B * w (i - j) else 0) :=
        ENNReal.tsum_le_tsum fun j => ENNReal.tsum_le_tsum fun i => hterm j i
    _ = ∑' i, ENNReal.ofReal (drop σ ε z i) * ∑' j, (if j ≤ i then B * w (i - j) else 0) := by
        rw [ENNReal.tsum_comm]; congr 1; funext i; rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' i, ENNReal.ofReal (drop σ ε z i) * (B * ∑' l, w l) :=
        ENNReal.tsum_le_tsum fun i => by gcongr; exact hinner i
    _ = (∑' i, ENNReal.ofReal (drop σ ε z i)) * (B * ∑' l, w l) := ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal (-Real.logb 2 ε) *
          (B * ENNReal.ofReal (3 * κ * (1 + Real.logb 2 (1 / κ)))) := by
        gcongr
        · exact tsum_drop_le hσ hσ1 hε0 hε1 z
        · exact tsum_min_le hκ0 hκ1
    _ = ENNReal.ofReal (6 * k * K * κ * (1 + Real.logb 2 (1 / κ)) * (-Real.logb 2 ε)) := by
        have hl : 0 ≤ -Real.logb 2 ε := by
          have := Real.logb_nonpos (b := 2) (by norm_num) hε0.le hε1; linarith
        rw [hB, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hl]
        congr 1; ring

/-! ## Estimate (2.6) and its untruncated form -/

/-- **(2.6)**, pointwise in the sample `z`.  Count the levels `j` whose parent cell has
`σ(Q_j(z)) ≥ 2^{-D}` and at which `z` is within `κ` parent widths of a boundary of the parent or
child cell; there take the information `log₂ (σ(Q_j(z)) / σ(Q_{j+1}(z)))` truncated at `C D`.
The expected total over the shift is at most `C₅ κ (1 + log₂(1/κ)) (1 + C) D`, `C₅ = 6 k K`. -/
theorem eq2_6 (σ : Set (Fin k → ℝ) → ℝ) (hσm : Monotone σ) (hσ1 : σ univ ≤ 1)
    (ν : Measure (Fin k → ℝ)) {K : ℝ} (hK : 0 ≤ K) (hν : ShiftSpread ν K)
    {κ C D : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (z : Fin k → ℝ) :
    ∫⁻ ω, ∑' j, ENNReal.ofReal (countedTrunc σ C D κ ω z j) ∂ν ≤
      ENNReal.ofReal (6 * k * K * κ * (1 + Real.logb 2 (1 / κ)) * ((1 + C) * D)) := by
  set ε : ℝ := (2 : ℝ) ^ (-((1 + C) * D)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
  have hlogε : Real.logb 2 ε = -((1 + C) * D) := Real.logb_rpow (by norm_num) (by norm_num)
  have hlogD : Real.logb 2 ((2 : ℝ) ^ (-D)) = -D := Real.logb_rpow (by norm_num) (by norm_num)
  have key := core_bound (σ := σ) (ε := ε) hσm hσ1 hK hν hκ0 hκ1 hε0 hε1 z
    (fun ω j => countedTrunc σ C D κ ω z j) ?_ ?_
  · rwa [hlogε, neg_neg] at key
  · intro ω j hpos
    simp only [countedTrunc] at hpos
    split_ifs at hpos with h
    · exact nearGrid_of_nearBdry h.2
    · exact absurd hpos (lt_irrefl 0)
  · intro ω j ρ hρ hbox hpos
    simp only [countedTrunc] at hpos ⊢
    split_ifs at hpos ⊢ with h
    · obtain ⟨ha, -⟩ := h
      have hs : σ (box z ρ) ≤ σ (cell ω (j + 1) z) := hσm hbox
      have hA : σ (cell ω j z) ≤ Mb σ ε z (1 / 2 ^ j) :=
        (hσm (cell_subset_box ω z j)).trans (le_max_left _ _)
      have ha0 : 0 < σ (cell ω j z) := lt_of_lt_of_le (by positivity) ha
      have hlogA : Real.logb 2 (σ (cell ω j z)) ≤ Real.logb 2 (Mb σ ε z (1 / 2 ^ j)) :=
        Real.logb_le_logb_of_le (by norm_num) ha0 hA
      have hlog2D : -D ≤ Real.logb 2 (σ (cell ω j z)) := by
        rw [← hlogD]; exact Real.logb_le_logb_of_le (by norm_num) (by positivity) ha
      unfold truncInfo
      by_cases hbε : σ (cell ω (j + 1) z) < ε
      · have hMρ : Mb σ ε z ρ = ε := max_eq_right (hs.trans hbε.le)
        rw [hMρ, hlogε]
        have : (if σ (cell ω (j + 1) z) = 0 then C * D
            else min (Real.logb 2 (σ (cell ω j z) / σ (cell ω (j + 1) z))) (C * D)) ≤ C * D := by
          split_ifs
          · exact le_rfl
          · exact min_le_right _ _
        nlinarith
      · push Not at hbε
        have hb0 : 0 < σ (cell ω (j + 1) z) := lt_of_lt_of_le hε0 hbε
        have hMρ : Mb σ ε z ρ ≤ σ (cell ω (j + 1) z) := max_le hs hbε
        rw [ite_eq_right hb0.ne']
        refine (min_le_left _ _).trans ?_
        rw [Real.logb_div ha0.ne' hb0.ne']
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Mb_pos hε0 z ρ) hMρ
        linarith
    · exact absurd hpos (lt_irrefl 0)

/-- **Untruncated form of (2.6)**, pointwise in `z`: if the atom of `z` has information at most
`D₀`, i.e. `σ{z} ≥ 2^{-D₀}`, then the untruncated information at the levels where `z` is within
`κ` parent widths of a parent or child boundary has expected total at most
`6 k K κ (1 + log₂(1/κ)) D₀`.  (`k = 1` is the one-dimensional case.) -/
theorem eq2_6_untrunc (σ : Set (Fin k → ℝ) → ℝ) (hσm : Monotone σ) (hσ1 : σ univ ≤ 1)
    (ν : Measure (Fin k → ℝ)) {K : ℝ} (hK : 0 ≤ K) (hν : ShiftSpread ν K)
    {κ D₀ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (z : Fin k → ℝ) (hz : (2 : ℝ) ^ (-D₀) ≤ σ {z}) :
    ∫⁻ ω, ∑' j, ENNReal.ofReal (countedFull σ κ ω z j) ∂ν ≤
      ENNReal.ofReal (6 * k * K * κ * (1 + Real.logb 2 (1 / κ)) * D₀) := by
  set ε : ℝ := (2 : ℝ) ^ (-D₀) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := hz.trans ((hσm (subset_univ _)).trans hσ1)
  have hlogε : Real.logb 2 ε = -D₀ := Real.logb_rpow (by norm_num) (by norm_num)
  have key := core_bound (σ := σ) (ε := ε) hσm hσ1 hK hν hκ0 hκ1 hε0 hε1 z
    (fun ω j => countedFull σ κ ω z j) ?_ ?_
  · rwa [hlogε, neg_neg] at key
  · intro ω j hpos
    simp only [countedFull] at hpos
    split_ifs at hpos with h
    · exact nearGrid_of_nearBdry h
    · exact absurd hpos (lt_irrefl 0)
  · intro ω j ρ hρ hbox hpos
    simp only [countedFull] at hpos ⊢
    split_ifs at hpos ⊢ with h
    · have hs : σ (box z ρ) ≤ σ (cell ω (j + 1) z) := hσm hbox
      have hza : σ {z} ≤ σ (cell ω j z) :=
        hσm (singleton_subset_iff.mpr (mem_cell_self ω z j))
      have hzb : σ {z} ≤ σ (cell ω (j + 1) z) :=
        hσm (singleton_subset_iff.mpr (mem_cell_self ω z (j + 1)))
      have ha0 : 0 < σ (cell ω j z) := lt_of_lt_of_le hε0 (hz.trans hza)
      have hb0 : 0 < σ (cell ω (j + 1) z) := lt_of_lt_of_le hε0 (hz.trans hzb)
      have hA : σ (cell ω j z) ≤ Mb σ ε z (1 / 2 ^ j) :=
        (hσm (cell_subset_box ω z j)).trans (le_max_left _ _)
      have hMρ : Mb σ ε z ρ ≤ σ (cell ω (j + 1) z) := max_le hs (hz.trans hzb)
      rw [Real.logb_div ha0.ne' hb0.ne']
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) ha0 hA
      have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Mb_pos hε0 z ρ) hMρ
      linarith
    · exact absurd hpos (lt_irrefl 0)

/-! ## Expectations over the sample `z ∼ σ` for a probability measure `σ` -/

lemma monotone_toReal (σ : Measure (Fin k → ℝ)) [IsFiniteMeasure σ] :
    Monotone fun s : Set (Fin k → ℝ) => (σ s).toReal :=
  fun _ t hst => ENNReal.toReal_mono (measure_ne_top σ t) (measure_mono hst)

/-- **(2.6)**: the expected total over the sample `z ∼ σ` and the shift `ω ∼ ν`. -/
theorem eq2_6_measure (σ : Measure (Fin k → ℝ)) [IsProbabilityMeasure σ]
    (ν : Measure (Fin k → ℝ)) {K : ℝ} (hK : 0 ≤ K) (hν : ShiftSpread ν K)
    {κ C D : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∫⁻ z, ∫⁻ ω, ∑' j, ENNReal.ofReal
        (countedTrunc (fun s => (σ s).toReal) C D κ ω z j) ∂ν ∂σ ≤
      ENNReal.ofReal (6 * k * K * κ * (1 + Real.logb 2 (1 / κ)) * ((1 + C) * D)) := by
  calc _ ≤ ∫⁻ _z, ENNReal.ofReal
          (6 * k * K * κ * (1 + Real.logb 2 (1 / κ)) * ((1 + C) * D)) ∂σ :=
        lintegral_mono fun z => eq2_6 _ (monotone_toReal σ) (by simp) ν hK hν hκ0 hκ1 hC hD z
    _ = _ := by simp

/-- **Untruncated form of (2.6)** in expectation over `z ∼ σ`: if `σ`-almost every sample is an
atom of mass at least `2^{-D₀}`, the expected total is at most `6 k K κ (1 + log₂(1/κ)) D₀`. -/
theorem eq2_6_untrunc_measure (σ : Measure (Fin k → ℝ)) [IsProbabilityMeasure σ]
    (ν : Measure (Fin k → ℝ)) {K : ℝ} (hK : 0 ≤ K) (hν : ShiftSpread ν K)
    {κ D₀ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hatom : ∀ᵐ z ∂σ, (2 : ℝ) ^ (-D₀) ≤ (σ {z}).toReal) :
    ∫⁻ z, ∫⁻ ω, ∑' j, ENNReal.ofReal
        (countedFull (fun s => (σ s).toReal) κ ω z j) ∂ν ∂σ ≤
      ENNReal.ofReal (6 * k * K * κ * (1 + Real.logb 2 (1 / κ)) * D₀) := by
  calc _ ≤ ∫⁻ _z, ENNReal.ofReal (6 * k * K * κ * (1 + Real.logb 2 (1 / κ)) * D₀) ∂σ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hatom] with z hz
        exact eq2_6_untrunc _ (monotone_toReal σ) (by simp) ν hK hν hκ0 hκ1 z hz
    _ = _ := by simp

/-! ## The uniform shift satisfies `ShiftSpread` -/

/-- One coordinate: for `w` uniform on `[0, 1)`, the grid `w + 2^{-j} ℤ` passes within `t` of `a`
with probability at most `6 * 2^j * t`. -/
lemma unif_one_dim (j : ℕ) (a t : ℝ) :
    volume.restrict (Ico (0 : ℝ) 1) {w : ℝ | ∃ n : ℤ, |a - (w + n / 2 ^ j)| ≤ t} ≤
      ENNReal.ofReal (6 * 2 ^ j * t) := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have hp1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  rcases le_or_gt 1 (6 * 2 ^ j * t) with hbig | hsmall
  · calc _ ≤ volume.restrict (Ico (0 : ℝ) 1) univ := measure_mono (subset_univ _)
      _ = 1 := by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp
      _ ≤ _ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hbig
  set n₁ : ℤ := ⌈(a - 1 - t) * 2 ^ j⌉ with hn₁
  set n₂ : ℤ := ⌊(a + t) * 2 ^ j⌋ with hn₂
  have hsub : {w : ℝ | ∃ n : ℤ, |a - (w + n / 2 ^ j)| ≤ t} ∩ Ico 0 1 ⊆
      ⋃ n ∈ Finset.Icc n₁ n₂, Icc (a - n / 2 ^ j - t) (a - n / 2 ^ j + t) := by
    rintro w ⟨⟨n, hn⟩, hw0, hw1⟩
    rw [abs_le] at hn
    simp only [mem_iUnion, Finset.mem_Icc, mem_Icc, exists_prop]
    refine ⟨n, ⟨?_, ?_⟩, by linarith, by linarith⟩
    · rw [hn₁, Int.ceil_le]
      have : a - 1 - t < n / 2 ^ j := by linarith
      rw [lt_div_iff₀ hp] at this; exact this.le
    · rw [hn₂, Int.le_floor]
      have : (n : ℝ) / 2 ^ j ≤ a + t := by linarith
      rwa [div_le_iff₀ hp] at this
  have hvol : ∀ n : ℤ, volume (Icc (a - n / 2 ^ j - t) (a - n / 2 ^ j + t)) =
      ENNReal.ofReal (2 * t) := by
    intro n; rw [Real.volume_Icc]; congr 1; ring
  have hcard : ((n₂ + 1 - n₁).toNat : ℝ) ≤ 3 * 2 ^ j := by
    have h1 : (n₂ : ℝ) ≤ (a + t) * 2 ^ j := Int.floor_le _
    have h2 : (a - 1 - t) * 2 ^ j ≤ n₁ := Int.le_ceil _
    rcases le_total 0 (n₂ + 1 - n₁) with h | h
    · have e : ((n₂ + 1 - n₁).toNat : ℝ) = ((n₂ + 1 - n₁ : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
      rw [e]; push_cast
      nlinarith
    · rw [Int.toNat_of_nonpos h]; simp
  have ht : 0 ≤ t ∨ t < 0 := le_or_gt 0 t
  rcases ht with ht | ht
  · rw [Measure.restrict_apply' measurableSet_Ico]
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp only [hvol, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_le_mul_of_nonneg_right hcard (by linarith : (0 : ℝ) ≤ 2 * t)]
  · have hempty : {w : ℝ | ∃ n : ℤ, |a - (w + n / 2 ^ j)| ≤ t} = ∅ := by
      ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_le]
      intro n; exact lt_of_lt_of_le ht (abs_nonneg _)
    rw [hempty, measure_empty]; exact zero_le

/-- The uniform shift on `[0, 1)^k`. -/
noncomputable def unifShift (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ => volume.restrict (Ico (0 : ℝ) 1)

lemma isProbabilityMeasure_restrict_Ico : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩

lemma isProbabilityMeasure_unifShift : IsProbabilityMeasure (unifShift k) := by
  have := isProbabilityMeasure_restrict_Ico
  unfold unifShift; infer_instance

/-- The uniform shift on `[0, 1)^k` satisfies `ShiftSpread` with `K = 6`. -/
theorem shiftSpread_unif : ShiftSpread (unifShift k) 6 := by
  intro c j a t _
  have := isProbabilityMeasure_restrict_Ico
  have hS : MeasurableSet {w : ℝ | ∃ n : ℤ, |a - (w + n / 2 ^ j)| ≤ t} := by
    have e : {w : ℝ | ∃ n : ℤ, |a - (w + n / 2 ^ j)| ≤ t} =
        ⋃ n : ℤ, {w : ℝ | |a - (w + n / 2 ^ j)| ≤ t} := by
      ext w; simp
    rw [e]
    exact MeasurableSet.iUnion fun n => (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hpres := measurePreserving_eval (fun _ : Fin k => volume.restrict (Ico (0 : ℝ) 1)) c
  have := hpres.measure_preimage hS.nullMeasurableSet
  calc unifShift k {ω | ∃ n : ℤ, |a - (ω c + n / 2 ^ j)| ≤ t}
      = volume.restrict (Ico (0 : ℝ) 1) {w : ℝ | ∃ n : ℤ, |a - (w + n / 2 ^ j)| ≤ t} := this
    _ ≤ _ := unif_one_dim j a t

end Boundary
end Halving
