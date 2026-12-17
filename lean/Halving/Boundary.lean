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

/-- The boundary event at level `j`, together with the event that the ball about `z` must be
shrunk to radius `2^{-i}` to fit into the child cell. -/
def Ev (κ : ℝ) (z : Fin k → ℝ) (j i : ℕ) : Set (Fin k → ℝ) :=
  {ω | NearGrid ω z (j + 1) (κ / 2 ^ j) ∧ (i = j ∨ NearGrid ω z (j + 1) (1 / 2 ^ i))}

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

end Boundary
end Halving
