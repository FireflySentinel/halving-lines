module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Int.Interval

/-!
# §3.3: interior conditions under a uniform random shift

A grid of mesh `w` shifted by `t` has its lines at `t + k w`, `k ∈ ℤ`.  For a fixed coordinate `x`
and a shift `t` uniform on `[0, M w)` (the root shift; `M ≥ 1`), the set of shifts that put `x`
within `ε w` of a grid line has Lebesgue measure at most `6 ε · M w`, i.e. probability at most
`6 ε`.  Applied to the `w`- and `z`-grids of width `2^B` (in the local coordinates (3.6)) with
`ε = ε₀`, the interior requirement of Lemma 3.2 fails for a fixed good position with probability
`O(ε₀)`.  At a child layer `j ≥ 1` of the random dyadic grids of §2.2 the left margin is uniform on
`[0, W/2)` and `W/2 = 2^{j-1} · (W/2^j)`, so `M = 2^{j-1}`.  `interior_of_not_near_grid` turns the
complement into the interior hypothesis of Lemma 3.2.
-/

@[expose] public section

namespace Halving.Likelihood

open MeasureTheory

theorem volume_near_grid_le (x w ε : ℝ) (hw : 0 < w) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (M : ℕ)
    (hM : 1 ≤ M) :
    volume {t : ℝ | t ∈ Set.Ico 0 (M * w) ∧ ∃ k : ℤ, |x - (t + k * w)| < ε * w}
      ≤ ENNReal.ofReal (6 * ε * (M * w)) := by
  set n : ℤ := ⌊x / w⌋ with hn
  have hnx : (n : ℝ) * w ≤ x := (le_div_iff₀ hw).mp (Int.floor_le _)
  have hxn : x < ((n : ℝ) + 1) * w := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)
  have hsub : {t : ℝ | t ∈ Set.Ico 0 (M * w) ∧ ∃ k : ℤ, |x - (t + k * w)| < ε * w} ⊆
      ⋃ k ∈ Finset.Icc (n - M) (n + 1), Set.Ioo (x - k * w - ε * w) (x - k * w + ε * w) := by
    rintro t ⟨⟨ht0, htM⟩, k, hk⟩
    have hk' := abs_lt.mp hk
    simp only [Set.mem_iUnion, Set.mem_Ioo, Finset.mem_Icc]
    refine ⟨k, ⟨?_, ?_⟩, by linarith [hk'.1, hk'.2], by linarith [hk'.1, hk'.2]⟩
    · -- k w > x - t - ε w > n w - M w - w
      have h1 : ((n : ℝ) - M - 1) * w < (k : ℝ) * w := by nlinarith [hk'.2]
      have h2 : ((n : ℝ) - M - 1) < (k : ℝ) := lt_of_mul_lt_mul_right h1 hw.le
      have h3 : n - (M : ℤ) - 1 < k := by exact_mod_cast h2
      omega
    · have h1 : (k : ℝ) * w < ((n : ℝ) + 2) * w := by nlinarith [hk'.1]
      have h2 : (k : ℝ) < (n : ℝ) + 2 := lt_of_mul_lt_mul_right h1 hw.le
      have h3 : k < n + 2 := by exact_mod_cast h2
      omega
  calc volume {t : ℝ | t ∈ Set.Ico 0 (M * w) ∧ ∃ k : ℤ, |x - (t + k * w)| < ε * w}
      ≤ volume (⋃ k ∈ Finset.Icc (n - M) (n + 1),
          Set.Ioo (x - k * w - ε * w) (x - k * w + ε * w)) := measure_mono hsub
    _ ≤ ∑ k ∈ Finset.Icc (n - M) (n + 1),
          volume (Set.Ioo (x - k * w - ε * w) (x - k * w + ε * w)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _k ∈ Finset.Icc (n - M) (n + 1), ENNReal.ofReal (2 * ε * w) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Real.volume_Ioo]
        congr 1; ring
    _ = ((M + 2 : ℕ) : ENNReal) * ENNReal.ofReal (2 * ε * w) := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        congr 2
        have : n + 1 + 1 - (n - (M : ℤ)) = ((M + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
    _ = ENNReal.ofReal (((M : ℝ) + 2) * (2 * ε * w)) := by
        rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (M:ℝ) + 2)]
        congr 1
        rw [show ((M:ℝ) + 2) = ((M + 2 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (6 * ε * (M * w)) := by
        apply ENNReal.ofReal_le_ofReal
        have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith [mul_nonneg hε hw.le]

/-- The cell of the shifted grid containing `x` is `[t + k w, t + k w + w)`.  If `x` is not within
`ε w` of any grid line, then `x` lies in this cell at distance at least `ε w` from both of its
endpoints.  For the grids of `W_j` and `Z_i` of width `2^B` (local coordinates (3.6)) with
`ε = ε₀`, this is the hypothesis of Lemma 3.2: `w(f) ∈ H`, `z(f) ∈ T`, at distance at
least `ε₀ 2^B` from the endpoints. -/
theorem interior_of_not_near_grid (x t w ε : ℝ) (hw : 0 < w)
    (hfar : ¬ ∃ k : ℤ, |x - (t + k * w)| < ε * w) :
    ∃ k : ℤ, (t + k * w ≤ x ∧ x < t + k * w + w) ∧
      (t + k * w + ε * w ≤ x ∧ x + ε * w ≤ t + k * w + w) := by
  set k : ℤ := ⌊(x - t) / w⌋ with hk
  have h1 : (k : ℝ) * w ≤ x - t := (le_div_iff₀ hw).mp (Int.floor_le _)
  have h2 : x - t < ((k : ℝ) + 1) * w := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)
  rw [add_mul, one_mul] at h2
  have hall : ∀ k' : ℤ, ε * w ≤ |x - (t + k' * w)| := by
    intro k'
    by_contra hlt
    exact hfar ⟨k', not_le.mp hlt⟩
  have a := hall k
  have b := hall (k + 1)
  push_cast at b
  rw [add_mul, one_mul] at b
  refine ⟨k, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rcases le_abs.mp a with h | h <;> linarith
  · rcases le_abs.mp b with h | h <;> linarith

end Halving.Likelihood
