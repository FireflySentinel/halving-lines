module

public import Halving.Covariance.Finite
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# §3.2 of the paper: dyadic cells and shifted grids

Coordinates in a segment are normalized as in §3.2: slopes s and abscissae x are measured so
that the depth-n slope cell S_n and the depth-n horizontal cell X_n are the dyadic cells
⌊2^n s⌋ and ⌊2^n x⌋, with left ends s_n and x_n.  For a shift θ and a width ℓ, the grid cell of
a value v is ⌊(v - θ)/ℓ⌋; grids of widths ℓ, 2ℓ, 4ℓ, … with the same shift are nested.

* W_j = y - s (x - x_j) and Z_i = y - s_i x ((3.6) and below).
* Interior θ ℓ δ v : v is at relative distance at least δ from the boundary of its cell
  (the boundary conditions of Lemma 3.2 and (3.12)).
* volume_not_interior_le : for a uniform shift the probability that a fixed value is not
  interior is at most 4δ.
-/

@[expose] public section

namespace Halving.Covariance

open Finset MeasureTheory

/-- Index of the dyadic cell of depth n containing t. -/
noncomputable def dcell (n : ℕ) (t : ℝ) : ℤ := ⌊(2 : ℝ) ^ n * t⌋

/-- Left end of the dyadic cell of depth n containing t. -/
noncomputable def dleft (n : ℕ) (t : ℝ) : ℝ := (dcell n t : ℝ) / 2 ^ n

/-- Index of the cell of width ℓ of the grid shifted by θ containing v. -/
noncomputable def gcell (θ ℓ v : ℝ) : ℤ := ⌊(v - θ) / ℓ⌋

/-- v is at relative distance at least δ from the boundary of its cell of width ℓ. -/
def Interior (θ ℓ δ v : ℝ) : Prop :=
  δ ≤ Int.fract ((v - θ) / ℓ) ∧ Int.fract ((v - θ) / ℓ) + δ < 1

theorem dleft_le (n : ℕ) (t : ℝ) : dleft n t ≤ t := by
  unfold dleft dcell
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact Int.floor_le _

theorem lt_dleft_add (n : ℕ) (t : ℝ) : t < dleft n t + 1 / 2 ^ n := by
  unfold dleft dcell
  rw [← add_div, lt_div_iff₀ (by positivity), mul_comm]
  exact Int.lt_floor_add_one _

theorem dleft_eq_of_dcell_eq {n : ℕ} {t t' : ℝ} (h : dcell n t = dcell n t') :
    dleft n t = dleft n t' := by
  unfold dleft; rw [h]

theorem floor_div_pow_eq {u u' : ℝ} (h : ⌊u⌋ = ⌊u'⌋) (p : ℕ) :
    ⌊u / 2 ^ p⌋ = ⌊u' / 2 ^ p⌋ := by
  have h2 : ((2 : ℝ) ^ p) = ((2 ^ p : ℕ) : ℝ) := by push_cast; ring
  rw [h2, Int.floor_div_natCast, Int.floor_div_natCast, h]

theorem dcell_mono {n m : ℕ} (hnm : n ≤ m) {t t' : ℝ} (h : dcell m t = dcell m t') :
    dcell n t = dcell n t' := by
  unfold dcell at *
  have e : ∀ t : ℝ, (2 : ℝ) ^ n * t = (2 : ℝ) ^ m * t / 2 ^ (m - n) := by
    intro t
    rw [show m = n + (m - n) by omega, pow_add]
    field_simp
    rw [show n + (m - n) - n = m - n by omega]
  rw [e t, e t']
  exact floor_div_pow_eq h _

theorem gcell_mono {θ ℓ v v' : ℝ} (hℓ : 0 < ℓ) (h : gcell θ ℓ v = gcell θ ℓ v') (p : ℕ) :
    gcell θ (2 ^ p * ℓ) v = gcell θ (2 ^ p * ℓ) v' := by
  unfold gcell at *
  have e : ∀ v : ℝ, (v - θ) / (2 ^ p * ℓ) = (v - θ) / ℓ / 2 ^ p := by
    intro v; rw [div_div, mul_comm]
  rw [e v, e v']
  exact floor_div_pow_eq h _

theorem abs_sub_lt_of_gcell_eq {θ ℓ v v' : ℝ} (hℓ : 0 < ℓ) (h : gcell θ ℓ v = gcell θ ℓ v') :
    |v - v'| < ℓ := by
  unfold gcell at h
  have h1 := Int.floor_le ((v - θ) / ℓ)
  have h2 := Int.lt_floor_add_one ((v - θ) / ℓ)
  have h3 := Int.floor_le ((v' - θ) / ℓ)
  have h4 := Int.lt_floor_add_one ((v' - θ) / ℓ)
  rw [h] at h1 h2
  have h5 : |(v - θ) / ℓ - (v' - θ) / ℓ| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hℓ, div_lt_one hℓ] at h5
  rwa [show v - θ - (v' - θ) = v - v' by ring] at h5

theorem abs_sub_lt_of_dcell_eq {n : ℕ} {t t' : ℝ} (h : dcell n t = dcell n t') :
    |t - t'| < 1 / 2 ^ n := by
  have h1 := dleft_le n t
  have h2 := lt_dleft_add n t
  have h3 := dleft_le n t'
  have h4 := lt_dleft_add n t'
  rw [dleft_eq_of_dcell_eq h] at h1 h2
  rw [abs_lt]; constructor <;> linarith

theorem gcell_eq_of_interior {θ ℓ δ v v' : ℝ} (hℓ : 0 < ℓ) (hI : Interior θ ℓ δ v)
    (h : |v' - v| ≤ δ * ℓ) : gcell θ ℓ v' = gcell θ ℓ v := by
  unfold gcell
  unfold Interior at hI
  set u := (v - θ) / ℓ
  have hu : |(v' - θ) / ℓ - u| ≤ δ := by
    rw [← sub_div, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ]
    rwa [show v' - θ - (v - θ) = v' - v by ring]
  rw [Int.floor_eq_iff]
  have hf := Int.floor_add_fract u
  rw [abs_le] at hu
  constructor <;> linarith [hI.1, hI.2]

/-! ### Uniform shifts -/

/-- For a uniformly distributed shift θ ∈ [0, N ℓ), the set of shifts for which a fixed value v
is not interior with margin δ has measure at most 4 δ N ℓ. -/
theorem volume_not_interior_le (v ℓ δ : ℝ) (hℓ : 0 < ℓ) (hδ : 0 ≤ δ) (N : ℕ) (hN : 1 ≤ N) :
    volume ({θ | ¬ Interior θ ℓ δ v} ∩ Set.Ico 0 (N * ℓ)) ≤ ENNReal.ofReal (4 * δ * (N * ℓ)) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases hδ2 : 1 / 2 ≤ δ
  · calc volume ({θ | ¬ Interior θ ℓ δ v} ∩ Set.Ico 0 (N * ℓ)) ≤ volume (Set.Ico (0:ℝ) (N * ℓ)) :=
          measure_mono Set.inter_subset_right
      _ = ENNReal.ofReal (N * ℓ - 0) := Real.volume_Ico
      _ ≤ ENNReal.ofReal (4 * δ * (N * ℓ)) := by
          apply ENNReal.ofReal_le_ofReal
          have : 0 ≤ (N : ℝ) * ℓ := by positivity
          nlinarith
  push_neg at hδ2
  set m₀ : ℤ := ⌈(v - N * ℓ - δ * ℓ) / ℓ⌉ with hm₀
  have hcover : {θ | ¬ Interior θ ℓ δ v} ∩ Set.Ico 0 (N * ℓ) ⊆
      ⋃ t ∈ range (N + 1), Set.Icc (v - (m₀ + t) * ℓ - δ * ℓ) (v - (m₀ + t) * ℓ + δ * ℓ) := by
    rintro θ ⟨hθ, hθ0, hθ1⟩
    simp only [Set.mem_setOf_eq, Interior, not_and_or, not_le, not_lt] at hθ
    -- a lattice point v - m ℓ within δ ℓ of θ
    obtain ⟨m, hm⟩ : ∃ m : ℤ, |(v - θ) / ℓ - m| ≤ δ := by
      have hf := Int.floor_add_fract ((v - θ) / ℓ)
      have hf0 := Int.fract_nonneg ((v - θ) / ℓ)
      have hf1 := Int.fract_lt_one ((v - θ) / ℓ)
      rcases hθ with h | h
      · refine ⟨⌊(v - θ) / ℓ⌋, ?_⟩
        rw [abs_le]; constructor <;> linarith
      · refine ⟨⌊(v - θ) / ℓ⌋ + 1, ?_⟩
        push_cast
        rw [abs_le]; constructor <;> linarith
    have hm' : |θ - (v - m * ℓ)| ≤ δ * ℓ := by
      have : θ - (v - m * ℓ) = -(((v - θ) / ℓ - m) * ℓ) := by field_simp; ring
      rw [this, abs_neg, abs_mul, abs_of_pos hℓ]
      exact mul_le_mul_of_nonneg_right hm hℓ.le
    rw [abs_le] at hm'
    have hmlo : m₀ ≤ m := by
      rw [hm₀, Int.ceil_le, div_le_iff₀ hℓ]
      linarith
    have hmhi : m ≤ m₀ + N := by
      have h1 : (m : ℝ) * ℓ ≤ v + δ * ℓ := by linarith
      have h2 : (v - N * ℓ - δ * ℓ) / ℓ ≤ m₀ := Int.le_ceil _
      rw [div_le_iff₀ hℓ] at h2
      have h3 : (m : ℝ) < m₀ + N + 1 := by
        by_contra hc
        push_neg at hc
        have : (m₀ + N + 1 : ℝ) * ℓ ≤ m * ℓ := mul_le_mul_of_nonneg_right hc hℓ.le
        nlinarith
      have : m < m₀ + N + 1 := by exact_mod_cast h3
      omega
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨(m - m₀).toNat, by omega, ?_⟩
    have ht : ((m - m₀).toNat : ℝ) = m - m₀ := by
      have : ((m - m₀).toNat : ℤ) = m - m₀ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [ht]
    constructor <;> nlinarith
  calc volume ({θ | ¬ Interior θ ℓ δ v} ∩ Set.Ico 0 (N * ℓ))
      ≤ volume (⋃ t ∈ range (N + 1),
          Set.Icc (v - (m₀ + t) * ℓ - δ * ℓ) (v - (m₀ + t) * ℓ + δ * ℓ)) := measure_mono hcover
    _ ≤ ∑ t ∈ range (N + 1),
          volume (Set.Icc (v - (m₀ + t) * ℓ - δ * ℓ) (v - (m₀ + t) * ℓ + δ * ℓ)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ t ∈ range (N + 1), ENNReal.ofReal (2 * δ * ℓ) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Real.volume_Icc]
        congr 1
        ring
    _ = ENNReal.ofReal ((N + 1) * (2 * δ * ℓ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (p := (N : ℝ) + 1) (q := 2 * δ * ℓ) (by positivity)]
        have e : ENNReal.ofReal ((N : ℝ) + 1) = ((N + 1 : ℕ) : ENNReal) := by
          rw [show ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
        rw [e]
    _ ≤ ENNReal.ofReal (4 * δ * (N * ℓ)) := by
        apply ENNReal.ofReal_le_ofReal
        have : 0 ≤ δ * ℓ := by positivity
        nlinarith

end Halving.Covariance
