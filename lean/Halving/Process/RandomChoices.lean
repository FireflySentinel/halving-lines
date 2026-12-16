module

public import Halving.Process
public import Halving.BoundaryDiscrete
public import Halving.Packing

/-!
# The random choices of §6.1

The random choice is the family `choiceFam ω` of processes
(`Packing.fam`, shared input `I` and parameters `Pa`) indexed by the scales
`ω : Fin L → Fin Pa.nR` with weights `wθ L Pa.δK ω = ∏ prD (ω k)` (§6.1: the scale of segment `l+1`
is `D_h`, `h = ω (l mod L)`, independent of the history and of the other segments).  The two
discrete shifts of segment `l+1` at the history `h` are chosen deterministically (`chooseP`): for the
terms `κs i` (`i < m`) of (2.6) (Lemma 2.6) at that history, summed over the end cells, strips and
selection outcomes with their probabilities and averaged over the scale with its law, the chosen
shifts make the sum of the terms, each divided by its average over the shifts, at most its average
(`pick`).  The shifts of segment `l+1` depend only on the records of the first `l` segments
(`thAt`, `thF`, recursion on `l`).

* 1. `pick`, `pick_le`: each term at the chosen point is at most `m` times its average.
* 2. Lemma 2.6 for the shifts of the process (margins `a/2^{J+1}` of the root side, `a < 2^J`, i.e.
  uniform on half the root side), any sample: `eq2_6_half`, `eq2_6_half_two` (plane,
  `≤ Kgrid κ C J' J · D`), `Kgrid_le` (`Kgrid ≤ (576 κ(1+log₂(1/κ)) + 32·2^{J'}/2^J)(1+C)`).  From
  `eq2_6_disc` (Halving/BoundaryDiscrete) after moving the sample off the shift lattice.
* §3–4 `mk`, `RecF_mk` (the records after `l` segments only depend on the random data of the
  first `l` segments), `scl`, `wθ`, `sum_wθ`, `sum_resample` (independence of the scales).
* 5. the trees of a segment in the coordinates of Lemma 2.6: `zN` (sample), `gshift` (grid
  shift), `cellAt_eq`, `σN` (`σ_e` as a set function), `tree_mass_eq`; the boundary term `Bterm`
  (`Boundary.countedTrunc` summed over the levels `j < Jt`), its value `Obj` at a history,
  `chooseP`; `sum_Bterm_le`, `sum_Obj_le` (average over the shifts `≤ Kgrid · D̄ ·` probability).
* 6. the construction: `thAt`, `thF`, `choiceFam`, `cho`, `thF_cho`, `shF`; `RecF_update`, `shF_update`
  (segment `l+1` up to its shifts does not depend on its own scale); **`hDbar`** (hypothesis of
  `Packing.avg_Dsel_eq`); `hw`, `hw1`; **`Obj_shift_le`** (each term at the chosen shifts `≤ m ×`
  its average over the shifts); `bnd` (the term of a flag in a segment), **`bnd_seg_le`**.
* 7. **`bnd_total`**: `E Σ_{l<n} Σ_selected bnd ≤ m · Kgrid · E Σ_selected D` (`Packing.Dsel`).
* 8. the form of `LowerBound.B_eq2_6`: `BT` on a `Rectangles.Tree`, `BT_le_Bterm`, `sum_atom` (`σ_e` is the
  conditional law of the point on the atom), **`BT_seg_le`**.
* 9. proximity to a midline implies the proximity of Lemma 2.6: `nearBdry_of_mid`,
  `nearBdry_of_ymid`, `nearBdry_of_ycell` (Lemma 5.3, vertical midline), `nearBdry_of_xcell`,
  `nearBdry_of_farB` (the midline flag of the
  leaves of information `> CD`, (6.8)), `nearBdry_of_xmid` (the first discard in the proof of
  Proposition 6.2, `|x_P - (x_j + 2^{-j-1})| < κ_x 2^{-j}`).
* 10. `tpath`, `cyl_tpath`, **`B_eq2_6_eq_BT`**: `LowerBound.B_eq2_6` on the tree of a segment with
  the path of child choices `tpath` is `BT`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Choices

open Finset Process

/-! ## 1. A shift below the average for several terms at once -/

section Pick

variable {X : Type*} [Fintype X] [Nonempty X] {m : ℕ}

/-- The sum of the terms at `x`, each divided by its total over `X`. -/
def normSum (F : Fin m → X → ℝ) (x : X) : ℝ := ∑ i, F i x / ∑ y, F i y

/-- A point minimizing `normSum`. -/
def pick (F : Fin m → X → ℝ) : X :=
  Classical.choose (exists_min_image univ (normSum F) univ_nonempty)

theorem pick_min (F : Fin m → X → ℝ) (y : X) : normSum F (pick F) ≤ normSum F y :=
  (Classical.choose_spec (exists_min_image univ (normSum F) univ_nonempty)).2 y (mem_univ y)

theorem sum_normSum_le (F : Fin m → X → ℝ) (hF : ∀ i x, 0 ≤ F i x) :
    ∑ y, normSum F y ≤ m := by
  unfold normSum
  rw [sum_comm]
  calc ∑ i, ∑ y, F i y / ∑ y', F i y' ≤ ∑ _i : Fin m, (1 : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        rw [← sum_div]
        rcases (sum_nonneg fun y _ => hF i y : (0 : ℝ) ≤ ∑ y, F i y).eq_or_lt with h | h
        · rw [← h, div_zero]; exact zero_le_one
        · rw [div_self h.ne']
    _ = m := by simp

/-- **Each term at the chosen point is at most (number of terms) × its average.** -/
theorem pick_le (F : Fin m → X → ℝ) (hF : ∀ i x, 0 ≤ F i x) (i : Fin m) :
    F i (pick F) ≤ m * ((∑ y, F i y) / Fintype.card X) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hmin : (Fintype.card X : ℝ) * normSum F (pick F) ≤ m := by
    calc (Fintype.card X : ℝ) * normSum F (pick F) = ∑ _y : X, normSum F (pick F) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ y, normSum F y := sum_le_sum fun y _ => pick_min F y
      _ ≤ m := sum_normSum_le F hF
  have hS0 : (0 : ℝ) ≤ ∑ y, F i y := sum_nonneg fun y _ => hF i y
  rcases hS0.eq_or_lt with h0 | hpos
  · have hz : F i (pick F) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun y _ => hF i y)).1 h0.symm (pick F) (mem_univ _)
    rw [hz, ← h0, zero_div, mul_zero]
  · have h1 : F i (pick F) / ∑ y, F i y ≤ normSum F (pick F) := by
      unfold normSum
      exact single_le_sum (f := fun j => F j (pick F) / ∑ y, F j y)
        (fun j _ => div_nonneg (hF j _) (sum_nonneg fun y _ => hF j y)) (mem_univ i)
    have h3 : (Fintype.card X : ℝ) * (F i (pick F) / ∑ y, F i y) ≤ m :=
      le_trans (mul_le_mul_of_nonneg_left h1 hX.le) hmin
    rw [← mul_div_assoc, div_le_iff₀ hpos, mul_comm (Fintype.card X : ℝ)] at h3
    rw [← mul_div_assoc, le_div_iff₀ hX]
    exact h3

end Pick

/-! ## 2. Lemma 2.6 for the discrete shifts of the process -/

section Grid

open Boundary

variable {k : ℕ}

/-- The grid shift, in units of the root side, for the margins `b / 2^M` of the root side.  The
process takes the margin `frac J a` times the half side, i.e. `M = J + 1`, `b = a < 2^J`. -/
def nshift {n : ℕ} (M : ℕ) (b : Fin k → Fin n) : Fin k → ℝ :=
  fun c => -(((b c : ℕ) : ℝ) / 2 ^ M)

lemma cell_succ_subset (ω z : Fin k → ℝ) (j : ℕ) : cell ω (j + 1) z ⊆ cell ω j z := by
  intro y hy c
  have := hy c
  unfold cellIdx at this ⊢
  have e : ∀ u : ℝ, ⌊u * 2 ^ j⌋ = ⌊u * 2 ^ (j + 1)⌋ / 2 := by
    intro u
    rw [mul_comm, mul_comm u]
    exact Rectangles.floor_half u j
  rw [e, e (z c - ω c), this]

lemma countedTrunc_nonneg {σ : Set (Fin k → ℝ) → ℝ} (hσm : Monotone σ) (hσ0 : ∀ S, 0 ≤ σ S)
    {C D κ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (ω z : Fin k → ℝ) (j : ℕ) :
    0 ≤ countedTrunc σ C D κ ω z j := by
  unfold countedTrunc truncInfo
  split_ifs with h1 h2
  · exact mul_nonneg hC hD
  · apply le_min _ (mul_nonneg hC hD)
    have hc : 0 < σ (cell ω (j + 1) z) := lt_of_le_of_ne (hσ0 _) (Ne.symm h2)
    have hp : σ (cell ω (j + 1) z) ≤ σ (cell ω j z) := hσm (cell_succ_subset ω z j)
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hc]; linarith
  · exact le_rfl

lemma cellIdx_nshift {n M i : ℕ} (hi : i ≤ M) (b : Fin k → Fin n) (y : Fin k → ℝ) (c : Fin k) :
    cellIdx (nshift M b) i y c =
      (⌊(2 : ℝ) ^ M * y c⌋ + ((b c : ℕ) : ℤ)) / ((2 ^ (M - i) : ℕ) : ℤ) := by
  unfold cellIdx nshift
  have e2 : (2 : ℝ) ^ M = 2 ^ i * 2 ^ (M - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  have hq : (0 : ℝ) < 2 ^ (M - i) := by positivity
  have hi0 : (0 : ℝ) < 2 ^ i := by positivity
  have e : (y c - -(((b c : ℕ) : ℝ) / 2 ^ M)) * 2 ^ i =
      ((2 : ℝ) ^ M * y c + (((b c : ℕ) : ℤ) : ℝ)) / (((2 ^ (M - i) : ℕ) : ℝ)) := by
    push_cast
    rw [e2]
    field_simp
    ring
  rw [e, Int.floor_div_natCast, Int.floor_add_intCast]

lemma cellIdx_nshift_congr {n M i : ℕ} (hi : i ≤ M) (b : Fin k → Fin n) {y y' : Fin k → ℝ}
    (c : Fin k) (h : ⌊(2 : ℝ) ^ M * y c⌋ = ⌊(2 : ℝ) ^ M * y' c⌋) :
    cellIdx (nshift M b) i y c = cellIdx (nshift M b) i y' c := by
  rw [cellIdx_nshift hi, cellIdx_nshift hi, h]

/-- Move a sample off the lattice `2^{-M} ℤ` without changing its `2^{-M}`-cells. -/
lemma exists_perturb (z : Fin k → ℝ) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z' : Fin k → ℝ, ∀ c, ⌊(2 : ℝ) ^ M * z' c⌋ = ⌊(2 : ℝ) ^ M * z c⌋ ∧
      (∀ n : ℤ, (2 : ℝ) ^ M * z' c ≠ n) ∧ z c ≤ z' c ∧ z' c - z c ≤ δ := by
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  refine ⟨fun c => z c + min (δ * 2 ^ M) ((⌊(2 : ℝ) ^ M * z c⌋ : ℝ) + 1 - 2 ^ M * z c) / 2 / 2 ^ M,
    fun c => ?_⟩
  set t := (2 : ℝ) ^ M * z c with ht
  have hg : 0 < (⌊t⌋ : ℝ) + 1 - t := by linarith [Int.lt_floor_add_one t]
  have hδM : 0 < δ * 2 ^ M := mul_pos hδ hM
  set s := min (δ * 2 ^ M) ((⌊t⌋ : ℝ) + 1 - t) / 2 with hs
  have hs0 : 0 < s := by rw [hs]; exact div_pos (lt_min hδM hg) two_pos
  have hs1 : s < (⌊t⌋ : ℝ) + 1 - t := by
    have := min_le_right (δ * 2 ^ M) ((⌊t⌋ : ℝ) + 1 - t); rw [hs]; linarith
  have hs2 : s ≤ δ * 2 ^ M / 2 := by
    have := min_le_left (δ * 2 ^ M) ((⌊t⌋ : ℝ) + 1 - t); rw [hs]; linarith
  have et : (2 : ℝ) ^ M * (z c + s / 2 ^ M) = t + s := by rw [ht]; field_simp
  have hfl : ⌊t + s⌋ = ⌊t⌋ := by
    rw [Int.floor_eq_iff]; constructor <;> linarith [Int.floor_le t]
  refine ⟨?_, fun n hn => ?_, ?_, ?_⟩
  · show ⌊(2 : ℝ) ^ M * (z c + s / 2 ^ M)⌋ = _
    rw [et, hfl]
  · change (2 : ℝ) ^ M * (z c + s / 2 ^ M) = n at hn
    rw [et] at hn
    have h1 : ⌊t + s⌋ = n := by rw [hn, Int.floor_intCast]
    rw [hfl] at h1
    have h2 := Int.floor_le t
    rw [h1] at h2
    linarith
  · show z c ≤ z c + s / 2 ^ M
    have : 0 < s / 2 ^ M := div_pos hs0 hM
    linarith
  · show z c + s / 2 ^ M - z c ≤ δ
    rw [add_sub_cancel_left, div_le_iff₀ hM]
    linarith

/-- **Lemma 2.6 (2.6) for the shifts of the process**: the margins `a / 2^{J+1}` of the root side,
`a < 2^J` uniform (uniform on half the root side), levels `j < J'`, any sample `z`. -/
theorem eq2_6_half (σ : Set (Fin k → ℝ) → ℝ) (hσm : Monotone σ) (hσ0 : ∀ S, 0 ≤ σ S)
    (hσ1 : σ Set.univ ≤ 1) {κ C D : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (z : Fin k → ℝ) {J J' : ℕ} (hJ : J' ≤ J) :
    (∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J', countedTrunc σ C D κ (nshift (J + 1) a) z j) /
        ((2 : ℝ) ^ J) ^ k ≤
      2 ^ k * (36 * k * (2 * κ) * (1 + Real.logb 2 (1 / (2 * κ))) * ((1 + C) * D) +
        8 * k * ((1 + C) * D) * 2 ^ J' / 2 ^ (J + 1)) := by
  obtain ⟨z', hz'⟩ := exists_perturb z (J + 1) (show 0 < κ / 2 ^ J' by positivity)
  have hidx : ∀ {n : ℕ} (b : Fin k → Fin n) (i : ℕ), i ≤ J + 1 → ∀ c,
      cellIdx (nshift (J + 1) b) i z' c = cellIdx (nshift (J + 1) b) i z c :=
    fun b i hi c => cellIdx_nshift_congr hi b c (hz' c).1
  have hcell : ∀ {n : ℕ} (b : Fin k → Fin n) (i : ℕ), i ≤ J + 1 →
      cell (nshift (J + 1) b) i z' = cell (nshift (J + 1) b) i z := by
    intro n b i hi
    ext y
    simp only [cell, Set.mem_setOf_eq, hidx b i hi]
  have hlo : ∀ {n : ℕ} (b : Fin k → Fin n) (i : ℕ), i ≤ J + 1 → ∀ c,
      lo (nshift (J + 1) b) i z' c = lo (nshift (J + 1) b) i z c := by
    intro n b i hi c
    unfold lo
    rw [hidx b i hi c]
  have hnear : ∀ a : Fin k → Fin (2 ^ J), ∀ j, j + 1 ≤ J' →
      NearBdry κ (nshift (J + 1) a) j z → NearBdry (2 * κ) (nshift (J + 1) a) j z' := by
    intro a j hj h
    have hr : κ / 2 ^ J' ≤ κ / 2 ^ j :=
      div_le_div_of_nonneg_left hκ0.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have e : 2 * κ / 2 ^ j = κ / 2 ^ j + κ / 2 ^ j := by ring
    have key : ∀ i, i ≤ J + 1 → NearCellBdry (nshift (J + 1) a) i z (κ / 2 ^ j) →
        NearCellBdry (nshift (J + 1) a) i z' (2 * κ / 2 ^ j) := by
      rintro i hi ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [hlo a i hi c, e]
      obtain ⟨-, -, h1, h2⟩ := hz' c
      rcases hc with hc | hc
      · left; linarith
      · right; linarith
    rcases h with h | h
    · exact Or.inl (key j (by omega) h)
    · exact Or.inr (key (j + 1) (by omega) h)
  have hpt : ∀ a : Fin k → Fin (2 ^ J), ∀ j ∈ range J',
      countedTrunc σ C D κ (nshift (J + 1) a) z j ≤
        countedTrunc σ C D (2 * κ) (nshift (J + 1) a) z' j := by
    intro a j hj
    have hjJ : j + 1 ≤ J' := by rw [mem_range] at hj; omega
    have htr : truncInfo σ C D (nshift (J + 1) a) z' j = truncInfo σ C D (nshift (J + 1) a) z j := by
      unfold truncInfo
      rw [hcell a j (by omega), hcell a (j + 1) (by omega)]
    unfold countedTrunc
    rw [hcell a j (by omega), htr]
    by_cases h : (2 : ℝ) ^ (-D) ≤ σ (cell (nshift (J + 1) a) j z) ∧ NearBdry κ (nshift (J + 1) a) j z
    · rw [if_pos h, if_pos ⟨h.1, hnear a j hjJ h.2⟩]
    · rw [if_neg h]
      have := countedTrunc_nonneg hσm hσ0 (κ := 2 * κ) hC hD (nshift (J + 1) a) z' j
      unfold countedTrunc at this
      rw [hcell a j (by omega), htr] at this
      exact this
  have hsum1 : ∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J', countedTrunc σ C D κ (nshift (J + 1) a) z j ≤
      ∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J', countedTrunc σ C D (2 * κ) (nshift (J + 1) a) z' j :=
    sum_le_sum fun a _ => sum_le_sum fun j hj => hpt a j hj
  set G : (Fin k → Fin (2 ^ (J + 1))) → ℝ :=
    fun b => ∑ j ∈ range J', countedTrunc σ C D (2 * κ) (nshift (J + 1) b) z' j with hGdef
  have hG0 : ∀ b, 0 ≤ G b := fun b => sum_nonneg fun j _ =>
    countedTrunc_nonneg hσm hσ0 hC hD _ _ _
  have hle2 : (2 : ℕ) ^ J ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let ι : (Fin k → Fin (2 ^ J)) → (Fin k → Fin (2 ^ (J + 1))) := fun a c => Fin.castLE hle2 (a c)
  have hι : Function.Injective ι := by
    intro a a' h
    funext c
    exact Fin.castLE_injective hle2 (congrFun h c)
  have hnι : ∀ a, nshift (J + 1) (ι a) = nshift (J + 1) a := by
    intro a; funext c; simp [nshift, ι]
  have hsum2 : ∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J',
      countedTrunc σ C D (2 * κ) (nshift (J + 1) a) z' j ≤ ∑ b, G b := by
    calc _ = ∑ a, G (ι a) := by simp only [hGdef, hnι]
      _ = ∑ b ∈ univ.image ι, G b := (sum_image fun a _ a' _ h => hι h).symm
      _ ≤ ∑ b, G b := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hG0 b
  set ω₀ : Fin k → ℝ := fun _ => -(((2 ^ (J + 1) - 1 : ℕ) : ℝ) / 2 ^ (J + 1)) with hω₀
  have hrev : ∀ b : Fin k → Fin (2 ^ (J + 1)),
      nshift (J + 1) b = dshift ω₀ (J + 1) (fun c => Fin.rev (b c)) := by
    intro b; funext c
    have hb : (b c : ℕ) + 1 ≤ 2 ^ (J + 1) := (b c).isLt
    have h1 : 1 ≤ 2 ^ (J + 1) := Nat.one_le_two_pow
    simp only [nshift, dshift, hω₀, Fin.val_rev]
    rw [Nat.cast_sub hb, Nat.cast_sub h1]
    push_cast
    ring
  have hsum3 : ∑ b, G b = ∑ b : Fin k → Fin (2 ^ (J + 1)), ∑ j ∈ range J',
      countedTrunc σ C D (2 * κ) (dshift ω₀ (J + 1) b) z' j := by
    simp only [hGdef, hrev]
    exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) Fin.revPerm) _ _ (fun b => rfl)
  have hz'' : ∀ c, ∀ n : ℤ, z' c ≠ ω₀ c + n / 2 ^ (J + 1) := by
    intro c n h
    apply (hz' c).2.1 (n - ((2 ^ (J + 1) - 1 : ℕ) : ℤ))
    rw [h, hω₀]
    push_cast
    field_simp
    ring
  have hmain := eq2_6_disc σ hσm hσ1 (by linarith : 0 < 2 * κ) (by linarith : 2 * κ ≤ 1) hC hD
    ω₀ z' (by omega : J' ≤ J + 1) hz''
  rw [← hsum3] at hmain
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ J) ^ k := by positivity
  have hpos' : (0 : ℝ) < ((2 : ℝ) ^ (J + 1)) ^ k := by positivity
  have e : ((2 : ℝ) ^ (J + 1)) ^ k = 2 ^ k * ((2 : ℝ) ^ J) ^ k := by
    rw [pow_succ, mul_pow, mul_comm]
  rw [div_le_iff₀ hpos'] at hmain
  rw [div_le_iff₀ hpos]
  calc _ ≤ ∑ b, G b := hsum1.trans hsum2
    _ ≤ _ := hmain
    _ = _ := by rw [e]; ring

/-- The constant of (2.6) in the plane for the shifts of the process. -/
def Kgrid (κ C : ℝ) (J' J : ℕ) : ℝ :=
  4 * (36 * 2 * (2 * κ) * (1 + Real.logb 2 (1 / (2 * κ))) * (1 + C) +
    8 * 2 * (1 + C) * 2 ^ J' / 2 ^ (J + 1))

theorem Kgrid_nonneg {κ C : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hC : 0 ≤ C) (J' J : ℕ) :
    0 ≤ Kgrid κ C J' J := by
  unfold Kgrid
  have : 0 ≤ Real.logb 2 (1 / (2 * κ)) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ (by linarith)]; linarith)
  positivity

theorem Kgrid_le {κ C : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hC : 0 ≤ C) (J' J : ℕ) :
    Kgrid κ C J' J ≤
      (576 * κ * (1 + Real.logb 2 (1 / κ)) + 32 * 2 ^ J' / 2 ^ J) * (1 + C) := by
  unfold Kgrid
  have hl : Real.logb 2 (1 / (2 * κ)) ≤ Real.logb 2 (1 / κ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) hκ0 (by linarith))
  have e : (2 : ℝ) ^ (J + 1) = 2 * 2 ^ J := by ring
  rw [e]
  have h2 : (0 : ℝ) < 2 ^ J := by positivity
  have hC1 : 0 ≤ 1 + C := by linarith
  have : 4 * (36 * 2 * (2 * κ) * (1 + Real.logb 2 (1 / (2 * κ))) * (1 + C)) ≤
      576 * κ * (1 + Real.logb 2 (1 / κ)) * (1 + C) := by
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 576 * κ * (1 + C))
    nlinarith
  have e2 : 4 * (8 * 2 * (1 + C) * 2 ^ J' / (2 * 2 ^ J)) = 32 * 2 ^ J' / 2 ^ J * (1 + C) := by
    field_simp; ring
  nlinarith

/-- (2.6) in the plane for the shifts of the process, as `K_grid · D`. -/
theorem eq2_6_half_two (σ : Set (Fin 2 → ℝ) → ℝ) (hσm : Monotone σ) (hσ0 : ∀ S, 0 ≤ σ S)
    (hσ1 : σ Set.univ ≤ 1) {κ C D : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (z : Fin 2 → ℝ) {J J' : ℕ} (hJ : J' ≤ J) :
    (∑ a : Fin 2 → Fin (2 ^ J), ∑ j ∈ range J', countedTrunc σ C D κ (nshift (J + 1) a) z j) /
        ((2 : ℝ) ^ J) ^ 2 ≤ Kgrid κ C J' J * D := by
  refine (eq2_6_half σ hσm hσ0 hσ1 hκ0 hκ1 hC hD z hJ).trans (le_of_eq ?_)
  unfold Kgrid
  push_cast
  ring

end Grid

/-! ## 3. The family of processes -/

section Family

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-- The random data of all segments. -/
abbrev ThFun (N : ℕ) (C : Type) (Pa : Params) : Type :=
  ℕ → C × List (SegRec N) → Fin (2 ^ Pa.J) × Fin (2 ^ Pa.J) × Fin Pa.nR

/-- The process with input `I`, parameters `Pa` and random data `th`. -/
def mk (I : Input N Φ C) (Pa : Params) (th : ThFun N C Pa) : Proc N Φ C :=
  { toInput := I, toParams := Pa, θ := th }

theorem stepRec_mk (I : Input N Φ C) (Pa : Params) (th th' : ThFun N C Pa) (l : ℕ)
    (h : th l = th' l) : (mk I Pa th).stepRec l = (mk I Pa th').stepRec l := by
  have e1 : (mk I Pa th).stepRec l = (mk I Pa (fun _ => th l)).stepRec l := rfl
  have e2 : (mk I Pa th').stepRec l = (mk I Pa (fun _ => th' l)).stepRec l := rfl
  rw [e1, e2, h]

/-- **The records after `l` segments only depend on the random data of the first `l`
segments.** -/
theorem RecF_mk (I : Input N Φ C) (Pa : Params) (th th' : ThFun N C Pa) :
    ∀ l, (∀ k < l, th k = th' k) → (mk I Pa th).RecF l = (mk I Pa th').RecF l
  | 0, _ => rfl
  | l + 1, h => by
    funext p c
    rw [Proc.RecF_succ, Proc.RecF_succ, RecF_mk I Pa th th' l (fun k hk => h k (by omega)),
      stepRec_mk I Pa th th' l (h l (by omega))]
    rfl

end Family

/-! ## 4. The scales: independent, with the law of §6.1 -/

section Scales

/-- The scale index of segment `l+1`: the coordinate `l mod L` of `ω` (independent coordinates
for the segments `l < L`). -/
def scl (L : ℕ) [NeZero L] {R : ℕ} (ω : Fin L → Fin R) (l : ℕ) : Fin R :=
  ω ⟨l % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne L))⟩

theorem scl_of_lt {L : ℕ} [NeZero L] {R : ℕ} (ω : Fin L → Fin R) {l : ℕ} (hl : l < L) :
    scl L ω l = ω ⟨l, hl⟩ := by
  unfold scl
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hl)

/-- The weight of a choice of scales: independent coordinates, each with the law `prD` of §6.1. -/
def wθ (L : ℕ) (δK : ℝ) {R : ℕ} (ω : Fin L → Fin R) : ℝ := ∏ k, Rectangles.prD δK R (ω k)

theorem sum_prD_fin {δK : ℝ} {R : ℕ} (hδ : 0 < δK) (hR : 1 ≤ R) :
    ∑ d : Fin R, Rectangles.prD δK R d = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun h => Rectangles.prD δK R h)]
  exact Rectangles.sum_prD hδ hR

theorem expect_D_fin {δK : ℝ} {R : ℕ} (hδ : 0 < δK) (hR : 1 ≤ R) :
    ∑ d : Fin R, Rectangles.prD δK R d * Rectangles.Dh δK d = Rectangles.Dbar δK R := by
  rw [Fin.sum_univ_eq_sum_range (fun h => Rectangles.prD δK R h * Rectangles.Dh δK h)]
  exact Rectangles.expect_D hδ hR

theorem wθ_nonneg {L : ℕ} {δK : ℝ} {R : ℕ} (hδ : 0 < δK) (hR : 1 ≤ R) (ω : Fin L → Fin R) :
    0 ≤ wθ L δK ω :=
  prod_nonneg fun k _ => (Rectangles.prD_pos hδ hR _).le

theorem sum_wθ {L : ℕ} {δK : ℝ} {R : ℕ} (hδ : 0 < δK) (hR : 1 ≤ R) :
    ∑ ω : Fin L → Fin R, wθ L δK ω = 1 := by
  unfold wθ
  rw [← Fintype.prod_sum (fun (_ : Fin L) (d : Fin R) => Rectangles.prD δK R d)]
  simp [sum_prD_fin hδ hR]

/-- **The scales are independent**: the scale of segment `k` can be resampled with its law. -/
theorem sum_resample {L R : ℕ} (p : Fin R → ℝ) (hp1 : ∑ d, p d = 1) (k : Fin L)
    (H : (Fin L → Fin R) → Fin R → ℝ) (hH : ∀ ω d d', H (Function.update ω k d') d = H ω d) :
    ∑ ω : Fin L → Fin R, (∏ j, p (ω j)) * H ω (ω k) =
      ∑ ω : Fin L → Fin R, (∏ j, p (ω j)) * ∑ d, p d * H ω d := by
  set r : (Fin L → Fin R) → ℝ := fun ω => ∏ j ∈ univ.erase k, p (ω j) with hrdef
  have hw : ∀ ω : Fin L → Fin R, ∏ j, p (ω j) = p (ω k) * r ω := fun ω =>
    (mul_prod_erase univ (fun j => p (ω j)) (mem_univ k)).symm
  have hr : ∀ (ω : Fin L → Fin R) d, r (Function.update ω k d) = r ω := by
    intro ω d
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  let e : (Fin L → Fin R) × Fin R ≃ (Fin L → Fin R) × Fin R :=
    { toFun := fun x => (Function.update x.1 k x.2, x.1 k)
      invFun := fun x => (Function.update x.1 k x.2, x.1 k)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  set F : (Fin L → Fin R) × Fin R → ℝ := fun x => p (x.1 k) * r x.1 * (p x.2 * H x.1 x.2) with hF
  have h1 : ∑ ω : Fin L → Fin R, (∏ j, p (ω j)) * ∑ d, p d * H ω d = ∑ x, F x := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    rw [hw, mul_sum]
  have h2 : ∑ x, F x = ∑ x, F (e x) := (Equiv.sum_comp e F).symm
  have h3 : ∀ x : (Fin L → Fin R) × Fin R,
      F (e x) = p x.2 * (p (x.1 k) * r x.1 * H x.1 (x.1 k)) := by
    rintro ⟨ω, d⟩
    have e1 : e (ω, d) = (Function.update ω k d, ω k) := rfl
    rw [e1, hF]
    simp only [Function.update_self, hr, hH]
    ring
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [h3]
  refine sum_congr rfl fun ω _ => ?_
  rw [← sum_mul, hp1, one_mul, hw]

end Scales

/-! ## 5. The boundary terms of a segment in the coordinates of Lemma 2.6 -/

section Geom

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (π : Proc N Φ C)

/-- The pair of discrete shifts as a vector. -/
def svec {J : ℕ} (a : Fin (2 ^ J) × Fin (2 ^ J)) : Fin 2 → Fin (2 ^ J) := ![a.1, a.2]

theorem svec_eq {J : ℕ} (a : Fin (2 ^ J) × Fin (2 ^ J)) :
    svec a = (piFinTwoEquiv fun _ => Fin (2 ^ J)).symm a := by
  funext i
  fin_cases i <;> rfl

/-- The sample in units of the root sides, measured from the unshifted corner: the abscissa
`(x - x₀)/(2ρ)` and the sheared ordinate `(y - s_c x - v Aρ|c|)/(2Aρ|c|)`. -/
def zN (h : C × List (SegRec N)) (c : C) (v : ℤ) (p : Fin N) : Fin 2 → ℝ :=
  ![(π.x p - hx0 h) / rootW h, (π.sy c p - (v : ℝ) * π.sh (hρ h) c) / π.rootH h c]

/-- The grid shift of segment `l+1` at the history `h`, in units of the root sides. -/
def gshift (l : ℕ) (h : C × List (SegRec N)) : Fin 2 → ℝ :=
  nshift (π.J + 1) (svec ((π.θ l h).1, (π.θ l h).2.1))

/-- **The cells of the tree of a segment are the cells `Q_j` of Lemma 2.6** for the grid shift
`gshift` and the sample `zN`. -/
theorem cellAt_eq (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (j : ℕ) (p : Fin N)
    (hW : 0 < rootW h) (hH : 0 < π.rootH h c) :
    π.cellAt l h c v j p = (Boundary.cellIdx (gshift π l h) j (zN π h c v p) 0,
      Boundary.cellIdx (gshift π l h) j (zN π h c v p) 1) := by
  have hρ0 : hρ h ≠ 0 := by
    unfold rootW at hW; intro h0; rw [h0] at hW; simp at hW
  have hs : π.sh (hρ h) c ≠ 0 := by
    unfold Proc.rootH at hH; intro h0; rw [h0] at hH; simp at hH
  simp only [Proc.cellAt, Rectangles.dyadicCell, Boundary.cellIdx, gshift, nshift, svec, zN,
    Proc.rootX, Proc.rootY, Proc.rootH, rootW, frac, Proc.sy, Matrix.cons_val_zero,
    Matrix.cons_val_one, Prod.mk.injEq]
  constructor
  · congr 1; field_simp; ring
  · congr 1; field_simp; ring

/-- `σ_e` of the segment as a set function in the coordinates `zN`. -/
def σN (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (S : Set (Fin 2 → ℝ)) : ℝ :=
  ∑ q : {p // p ∈ π.locSet h c v}, π.σloc prev l h c v q * (if zN π h c v q.1 ∈ S then 1 else 0)

theorem σN_nonneg (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (S : Set (Fin 2 → ℝ)) : 0 ≤ σN π prev l h c v S :=
  sum_nonneg fun q _ => mul_nonneg (π.σloc_nonneg prev l h c v q) (by split_ifs <;> norm_num)

theorem σN_mono (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) : Monotone (σN π prev l h c v) := by
  intro S T hST
  apply sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_left _ (π.σloc_nonneg prev l h c v q)
  by_cases hS : zN π h c v q.1 ∈ S
  · rw [if_pos hS, if_pos (hST hS)]
  · rw [if_neg hS]; split_ifs <;> norm_num

theorem σN_univ_le (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) : σN π prev l h c v Set.univ ≤ 1 := by
  unfold σN
  simp only [Set.mem_univ, if_true, mul_one]
  by_cases hne : (π.locSet h c v).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    rw [π.σloc_sum prev l h c v hp₀]
  · have : IsEmpty {p // p ∈ π.locSet h c v} := ⟨fun q => hne ⟨q.1, q.2⟩⟩
    rw [Finset.univ_eq_empty, sum_empty]; norm_num

/-- **The masses of the tree cells are the `σ_e`-masses of the cells `Q_j` of Lemma 2.6.** -/
theorem tree_mass_eq (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N))
    (c : C) (v : ℤ) (p : Fin N) (hg : π.Good h c v p) (j : ℕ) (q : {q // q ∈ π.locSet h c v}) :
    (π.tree prev l h c v p hg).mass j q =
      σN π prev l h c v (Boundary.cell (gshift π l h) j (zN π h c v q.1)) := by
  have hcell : ∀ y : {q // q ∈ π.locSet h c v},
      (zN π h c v y.1 ∈ Boundary.cell (gshift π l h) j (zN π h c v q.1) ↔
        (π.tree prev l h c v p hg).cell j y = (π.tree prev l h c v p hg).cell j q) := by
    intro y
    show (∀ c', Boundary.cellIdx (gshift π l h) j (zN π h c v y.1) c' =
        Boundary.cellIdx (gshift π l h) j (zN π h c v q.1) c') ↔
      π.cellAt l h c v j y.1 = π.cellAt l h c v j q.1
    rw [cellAt_eq π l h c v j y.1 (π.rootW_pos hg) (π.rootH_pos hg),
      cellAt_eq π l h c v j q.1 (π.rootW_pos hg) (π.rootH_pos hg), Prod.mk.injEq,
      Fin.forall_fin_two]
  unfold Rectangles.Tree.mass Rectangles.Tree.node σN
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : (π.tree prev l h c v p hg).cell j y = (π.tree prev l h c v p hg).cell j q
  · rw [if_pos hy, if_pos ((hcell y).2 hy), mul_one]; rfl
  · rw [if_neg hy, if_neg (fun h' => hy ((hcell y).1 h')), mul_zero]

/-- **The boundary term of (2.6)** at the point `p` of segment `l+1` with history `h`, end cell
`c`, strip `v`, scale `D` and discrete shifts `a`: the information of the levels `j < Jt`,
truncated at `C D`, counted when the parent has `σ_e`-mass `≥ 2^{-D}` and the sample is within `κ`
times the parent side of a boundary of the parent or of a child (`Boundary.countedTrunc`). -/
def Bterm (prev : Fin N → C → List (SegRec N)) (κ D : ℝ) (Jt l : ℕ) (h : C × List (SegRec N))
    (c : C) (v : ℤ) (a : Fin (2 ^ π.J) × Fin (2 ^ π.J)) (p : Fin N) : ℝ :=
  ∑ j ∈ range Jt, Boundary.countedTrunc (σN π prev l h c v) π.Cc D κ (nshift (π.J + 1) (svec a))
    (zN π h c v p) j

/-- **The boundary term at the history `h` of segment `l+1`** as a function of the discrete
shifts `a`: summed over the flags with this history whose segment is selected (all end cells,
strips and selection outcomes, with their probabilities) and averaged over the scale with its law
`prD`. -/
def Obj (prev : Fin N → C → List (SegRec N)) (κ : ℝ) (Jt l : ℕ) (h : C × List (SegRec N))
    (a : Fin (2 ^ π.J) × Fin (2 ^ π.J)) : ℝ :=
  ∑ g, π.μ g * (if π.histW prev l g = h ∧ π.selected l g
    then ∑ d : Fin π.nR, Rectangles.prD π.δK π.nR d * Bterm π prev κ (Rectangles.Dh π.δK d) Jt l h
      (π.cell (l + 1) (π.S g)) (π.vIdx (hρ h) (π.cell (l + 1) (π.S g)) (π.P g)) a (π.P g)
    else 0)

instance instNonemptyFinTwoPow (J : ℕ) : Nonempty (Fin (2 ^ J)) := ⟨⟨0, Nat.two_pow_pos J⟩⟩

/-- **The shifts chosen at the history `h` of segment `l+1`** (`pick` for the terms `κs i`). -/
def chooseP {m : ℕ} (κs : Fin m → ℝ) (Jt : ℕ) (prev : Fin N → C → List (SegRec N)) (l : ℕ)
    (h : C × List (SegRec N)) : Fin (2 ^ π.J) × Fin (2 ^ π.J) :=
  pick fun i a => Obj π prev (κs i) Jt l h a

theorem Obj_mk' {Pa : Params} (I : Input N Φ C) (th th' : ℕ → C × List (SegRec N) →
    Fin (2 ^ Pa.J) × Fin (2 ^ Pa.J) × Fin Pa.nR) (prev : Fin N → C → List (SegRec N)) (κ : ℝ)
    (Jt l : ℕ) (h : C × List (SegRec N)) (a : Fin (2 ^ Pa.J) × Fin (2 ^ Pa.J)) :
    Obj ({ toInput := I, toParams := Pa, θ := th } : Proc N Φ C) prev κ Jt l h a =
      Obj ({ toInput := I, toParams := Pa, θ := th' } : Proc N Φ C) prev κ Jt l h a := rfl

theorem Bterm_nonneg (prev : Fin N → C → List (SegRec N)) (κ : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hC : 0 ≤ π.Cc) (Jt l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (a : Fin (2 ^ π.J) × Fin (2 ^ π.J)) (p : Fin N) : 0 ≤ Bterm π prev κ D Jt l h c v a p :=
  sum_nonneg fun j _ => countedTrunc_nonneg (σN_mono π _ _ _ _ _) (σN_nonneg π _ _ _ _ _) hC hD
    _ _ _

theorem Obj_nonneg (prev : Fin N → C → List (SegRec N)) (κ : ℝ) (Jt l : ℕ)
    (h : C × List (SegRec N)) (a : Fin (2 ^ π.J) × Fin (2 ^ π.J)) (hδ : 0 < π.δK) (hR : 1 ≤ π.nR)
    (hC : 0 ≤ π.Cc) : 0 ≤ Obj π prev κ Jt l h a := by
  unfold Obj
  refine sum_nonneg fun g _ => mul_nonneg (π.μ_pos g).le ?_
  split_ifs
  · exact sum_nonneg fun d _ => mul_nonneg (Rectangles.prD_pos hδ hR _).le
      (Bterm_nonneg π _ _ (Rectangles.Dh_pos hδ _).le hC _ _ _ _ _ _ _)
  · exact le_rfl

/-- **The average of a boundary term over the shifts** (Lemma 2.6, `eq2_6_half_two`). -/
theorem sum_Bterm_le (prev : Fin N → C → List (SegRec N)) {κ D : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2)
    (hD : 0 ≤ D) {Jt : ℕ} (hJt : Jt ≤ π.J) (hC : 0 ≤ π.Cc) (l : ℕ) (h : C × List (SegRec N))
    (c : C) (v : ℤ) (p : Fin N) :
    ∑ a, Bterm π prev κ D Jt l h c v a p ≤ Kgrid κ π.Cc Jt π.J * D * ((2 : ℝ) ^ π.J) ^ 2 := by
  have e : ∑ a : Fin (2 ^ π.J) × Fin (2 ^ π.J), Bterm π prev κ D Jt l h c v a p =
      ∑ b : Fin 2 → Fin (2 ^ π.J), ∑ j ∈ range Jt, Boundary.countedTrunc (σN π prev l h c v) π.Cc D
        κ (nshift (π.J + 1) b) (zN π h c v p) j :=
    Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin (2 ^ π.J)).symm _ _ fun a => by
      simp only [Bterm, svec_eq]
  rw [e]
  have := eq2_6_half_two (σN π prev l h c v) (σN_mono π _ _ _ _ _) (σN_nonneg π _ _ _ _ _)
    (σN_univ_le π _ _ _ _ _) hκ0 hκ1 hC hD (zN π h c v p) hJt
  rwa [div_le_iff₀ (by positivity)] at this

/-- **The average of `Obj` over the shifts is at most `K_grid D̄` times the probability of the
selected flags with the history `h`.** -/
theorem sum_Obj_le (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N))
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) {Jt : ℕ} (hJt : Jt ≤ π.J) (hδ : 0 < π.δK)
    (hR : 1 ≤ π.nR) (hC : 0 ≤ π.Cc) :
    (∑ a, Obj π prev κ Jt l h a) / ((2 : ℝ) ^ π.J) ^ 2 ≤
      Kgrid κ π.Cc Jt π.J * Rectangles.Dbar π.δK π.nR *
        ∑ g, π.μ g * (if π.histW prev l g = h ∧ π.selected l g then 1 else 0) := by
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ π.J) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  unfold Obj
  rw [sum_comm, mul_sum, sum_mul]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_sum]
  by_cases hc : π.histW prev l g = h ∧ π.selected l g
  · simp only [if_pos hc, mul_one]
    have h1 : ∑ a, ∑ d : Fin π.nR, Rectangles.prD π.δK π.nR d * Bterm π prev κ (Rectangles.Dh π.δK d) Jt l h
        (π.cell (l + 1) (π.S g)) (π.vIdx (hρ h) (π.cell (l + 1) (π.S g)) (π.P g)) a (π.P g) ≤
        ∑ d : Fin π.nR, Rectangles.prD π.δK π.nR d *
          (Kgrid κ π.Cc Jt π.J * Rectangles.Dh π.δK d * ((2 : ℝ) ^ π.J) ^ 2) := by
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_Bterm_le π prev hκ0 hκ1 (Rectangles.Dh_pos hδ _).le hJt hC _ _ _ _ _)
        (Rectangles.prD_pos hδ hR _).le
    have h2 : ∑ d : Fin π.nR, Rectangles.prD π.δK π.nR d *
        (Kgrid κ π.Cc Jt π.J * Rectangles.Dh π.δK d * ((2 : ℝ) ^ π.J) ^ 2) =
        Kgrid κ π.Cc Jt π.J * Rectangles.Dbar π.δK π.nR * ((2 : ℝ) ^ π.J) ^ 2 := by
      rw [← expect_D_fin hδ hR, mul_sum, sum_mul]
      exact sum_congr rfl fun d _ => by ring
    calc π.μ g * ∑ a, ∑ d : Fin π.nR, Rectangles.prD π.δK π.nR d * Bterm π prev κ (Rectangles.Dh π.δK d) Jt
          l h (π.cell (l + 1) (π.S g)) (π.vIdx (hρ h) (π.cell (l + 1) (π.S g)) (π.P g)) a (π.P g)
        ≤ π.μ g * (Kgrid κ π.Cc Jt π.J * Rectangles.Dbar π.δK π.nR * ((2 : ℝ) ^ π.J) ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) (π.μ_pos g).le
      _ = _ := by ring
  · simp only [if_neg hc, mul_zero, sum_const_zero, zero_mul, le_refl]

end Geom

/-! ## 6. The construction -/

section Construction

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]
variable (I : Input N Φ C) (Pa : Params) {m : ℕ} (κs : Fin m → ℝ) (Jt L : ℕ) [NeZero L]

/-- The random data after the shifts of the segments `< n` have been chosen: the scales are
`scl L ω`; the shifts of segment `l+1` (`l < n`) at the history `h` are `chooseP` for the
process with the earlier choices. -/
def thAt (ω : Fin L → Fin Pa.nR) : ℕ → ThFun N C Pa
  | 0 => fun l _ => (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩, scl L ω l)
  | n + 1 => fun l h => if l = n then
      ((chooseP (mk I Pa (thAt ω n)) κs Jt ((mk I Pa (thAt ω n)).RecF n) n h).1,
       (chooseP (mk I Pa (thAt ω n)) κs Jt ((mk I Pa (thAt ω n)).RecF n) n h).2, scl L ω l)
    else thAt ω n l h

/-- **The random data for the scales `ω`**: segment `l+1` uses the scale `scl L ω l` and the
shifts chosen at its history, given the choices of the segments `≤ l`. -/
def thF (ω : Fin L → Fin Pa.nR) : ThFun N C Pa := fun l h => thAt I Pa κs Jt L ω (l + 1) l h

/-- **The family of processes** (`Packing.fam`): input `I`, parameters `Pa`, and for the scales
`ω : Fin L → Fin Pa.nR` the random data `thF ω`; the weights are `wθ L Pa.δK`. -/
def choiceFam (ω : Fin L → Fin Pa.nR) : Proc N Φ C := Packing.fam I Pa (thF I Pa κs Jt L) ω

theorem choiceFam_eq (ω : Fin L → Fin Pa.nR) :
    choiceFam I Pa κs Jt L ω = mk I Pa (thF I Pa κs Jt L ω) := rfl

theorem choiceFam_toInput (ω : Fin L → Fin Pa.nR) : (choiceFam I Pa κs Jt L ω).toInput = I := rfl

theorem choiceFam_μ (ω : Fin L → Fin Pa.nR) : (choiceFam I Pa κs Jt L ω).μ = I.μ := rfl

theorem thF_eq_θ (ω : Fin L → Fin Pa.nR) (l : ℕ) (h : C × List (SegRec N)) :
    thF I Pa κs Jt L ω l h = (choiceFam I Pa κs Jt L ω).θ l h := rfl

theorem choiceFam_toParams (ω : Fin L → Fin Pa.nR) : (choiceFam I Pa κs Jt L ω).toParams = Pa := rfl

theorem thAt_succ_ne (ω : Fin L → Fin Pa.nR) {n l : ℕ} (hl : l ≠ n) :
    thAt I Pa κs Jt L ω (n + 1) l = thAt I Pa κs Jt L ω n l := by
  funext h
  show (if l = n then _ else _) = _
  rw [if_neg hl]

theorem thF_def (ω : Fin L → Fin Pa.nR) (l : ℕ) (h : C × List (SegRec N)) :
    thF I Pa κs Jt L ω l h =
      ((chooseP (mk I Pa (thAt I Pa κs Jt L ω l)) κs Jt
          ((mk I Pa (thAt I Pa κs Jt L ω l)).RecF l) l h).1,
        (chooseP (mk I Pa (thAt I Pa κs Jt L ω l)) κs Jt
          ((mk I Pa (thAt I Pa κs Jt L ω l)).RecF l) l h).2, scl L ω l) := by
  show (if l = l then _ else _) = _
  exact if_pos rfl

theorem thAt_stable (ω : Fin L → Fin Pa.nR) :
    ∀ n k, k < n → thAt I Pa κs Jt L ω n k = thF I Pa κs Jt L ω k
  | 0, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, k, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · rw [thAt_succ_ne I Pa κs Jt L ω (by omega : k ≠ n)]
      exact thAt_stable ω n k hk'
    · rfl

theorem RecF_choiceFam (ω : Fin L → Fin Pa.nR) (l : ℕ) :
    (choiceFam I Pa κs Jt L ω).RecF l = (mk I Pa (thAt I Pa κs Jt L ω l)).RecF l :=
  RecF_mk I Pa _ _ l fun k hk => (thAt_stable I Pa κs Jt L ω l k hk).symm

/-- The chosen shifts only depend on the input, the parameters and the records `prev`. -/
theorem chooseP_mk (th th' : ThFun N C Pa) (prev : Fin N → C → List (SegRec N)) (l : ℕ)
    (h : C × List (SegRec N)) :
    chooseP (mk I Pa th) κs Jt prev l h = chooseP (mk I Pa th') κs Jt prev l h := rfl

theorem chooseP_choiceFam (ω ω' : Fin L → Fin Pa.nR) (prev : Fin N → C → List (SegRec N)) (l : ℕ)
    (h : C × List (SegRec N)) :
    chooseP (choiceFam I Pa κs Jt L ω) κs Jt prev l h = chooseP (choiceFam I Pa κs Jt L ω') κs Jt prev l h :=
  chooseP_mk I Pa κs Jt (thF I Pa κs Jt L ω) (thF I Pa κs Jt L ω') prev l h

/-- The shifts chosen for segment `l+1` of `choiceFam ω` at the history `h`. -/
def cho (ω : Fin L → Fin Pa.nR) (l : ℕ) (h : C × List (SegRec N)) :
    Fin (2 ^ Pa.J) × Fin (2 ^ Pa.J) :=
  chooseP (choiceFam I Pa κs Jt L ω) κs Jt ((choiceFam I Pa κs Jt L ω).RecF l) l h

/-- **The random data of segment `l+1` at the history `h`**: the shifts `cho` (computed from the
records of the first `l` segments) and the scale `scl L ω l`. -/
theorem thF_cho (ω : Fin L → Fin Pa.nR) (l : ℕ) (h : C × List (SegRec N)) :
    thF I Pa κs Jt L ω l h =
      ((cho I Pa κs Jt L ω l h).1, (cho I Pa κs Jt L ω l h).2, scl L ω l) := by
  rw [thF_def, ← RecF_choiceFam, chooseP_mk I Pa κs Jt (thAt I Pa κs Jt L ω l) (thF I Pa κs Jt L ω)]
  rfl

theorem cho_congr (ω ω' : Fin L → Fin Pa.nR) (l : ℕ) (h : C × List (SegRec N))
    (hR : (choiceFam I Pa κs Jt L ω).RecF l = (choiceFam I Pa κs Jt L ω').RecF l) :
    cho I Pa κs Jt L ω l h = cho I Pa κs Jt L ω' l h := by
  unfold cho
  rw [hR]
  exact chooseP_choiceFam I Pa κs Jt L ω ω' _ l h

theorem scale_choiceFam (ω : Fin L → Fin Pa.nR) (l : ℕ) (h : C × List (SegRec N)) :
    ((choiceFam I Pa κs Jt L ω).θ l h).2.2 = scl L ω l := by
  show (thF I Pa κs Jt L ω l h).2.2 = _
  rw [thF_cho]

theorem Dsc_choiceFam (ω : Fin L → Fin Pa.nR) (l : ℕ) (g : Φ) :
    (choiceFam I Pa κs Jt L ω).Dsc l g = Rectangles.Dh Pa.δK (scl L ω l) := by
  show Rectangles.Dh Pa.δK (((choiceFam I Pa κs Jt L ω).θ l _).2.2 : ℕ) = _
  rw [scale_choiceFam]

theorem scl_update {ω : Fin L → Fin Pa.nR} {k : Fin L} {d : Fin Pa.nR} {j : ℕ} (hj : j < k.val) :
    scl L (Function.update ω k d) j = scl L ω j := by
  unfold scl
  apply Function.update_of_ne
  intro h
  have h1 := congrArg Fin.val h
  simp only at h1
  rw [Nat.mod_eq_of_lt (by omega : j < L)] at h1
  omega

/-- The random data of the segments `≤ j < k` do not depend on the scale of segment `k+1`. -/
theorem thF_update (ω : Fin L → Fin Pa.nR) (k : Fin L) (d : Fin Pa.nR) :
    ∀ j, j < k.val → thF I Pa κs Jt L (Function.update ω k d) j = thF I Pa κs Jt L ω j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hR : (choiceFam I Pa κs Jt L (Function.update ω k d)).RecF j = (choiceFam I Pa κs Jt L ω).RecF j :=
      RecF_mk I Pa _ _ j fun i hi => ih i hi (by omega)
    funext h
    rw [thF_cho, thF_cho, cho_congr I Pa κs Jt L (Function.update ω k d) ω j h hR,
      scl_update Pa L hj]

/-- **The process up to segment `l` does not depend on the scale of segment `l+1`.** -/
theorem RecF_update (ω : Fin L → Fin Pa.nR) {l : ℕ} (hl : l < L) (d : Fin Pa.nR) :
    (choiceFam I Pa κs Jt L (Function.update ω ⟨l, hl⟩ d)).RecF l = (choiceFam I Pa κs Jt L ω).RecF l :=
  RecF_mk I Pa _ _ l fun i hi => thF_update I Pa κs Jt L ω ⟨l, hl⟩ d i hi

/-- The discrete shifts of segment `l+1` at the history `h`. -/
def shF (ω : Fin L → Fin Pa.nR) (l : ℕ) (h : C × List (SegRec N)) :
    Fin (2 ^ Pa.J) × Fin (2 ^ Pa.J) :=
  (((choiceFam I Pa κs Jt L ω).θ l h).1, ((choiceFam I Pa κs Jt L ω).θ l h).2.1)

/-- **The shifts of segment `l+1` do not depend on its scale.** -/
theorem shF_eq_cho (ω : Fin L → Fin Pa.nR) (l : ℕ) (h : C × List (SegRec N)) :
    shF I Pa κs Jt L ω l h = cho I Pa κs Jt L ω l h := by
  show ((thF I Pa κs Jt L ω l h).1, (thF I Pa κs Jt L ω l h).2.1) = _
  rw [thF_cho]

theorem shF_update (ω : Fin L → Fin Pa.nR) {l : ℕ} (hl : l < L) (d : Fin Pa.nR) :
    shF I Pa κs Jt L (Function.update ω ⟨l, hl⟩ d) l = shF I Pa κs Jt L ω l := by
  funext h
  rw [shF_eq_cho, shF_eq_cho,
    cho_congr I Pa κs Jt L (Function.update ω ⟨l, hl⟩ d) ω l h (RecF_update I Pa κs Jt L ω hl d)]

/-- **`hDbar` of `Packing.avg_Dsel_eq`**: the scale of every segment has mean `D̄` over the random
choice, whatever the flag. -/
theorem hDbar (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (l : ℕ) (g : Φ) :
    Packing.avg (wθ L Pa.δK) (fun ω => (choiceFam I Pa κs Jt L ω).Dsc l g) = Rectangles.Dbar Pa.δK Pa.nR := by
  set k : Fin L := ⟨l % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne L))⟩ with hk
  have e : ∀ ω : Fin L → Fin Pa.nR, (choiceFam I Pa κs Jt L ω).Dsc l g = Rectangles.Dh Pa.δK (ω k) :=
    fun ω => by rw [Dsc_choiceFam]; rfl
  have h1 := sum_resample (fun d : Fin Pa.nR => Rectangles.prD Pa.δK Pa.nR d) (sum_prD_fin hδ hR) k
    (fun _ d => Rectangles.Dh Pa.δK d) (fun _ _ _ => rfl)
  have h2 := sum_wθ (L := L) hδ hR
  unfold wθ at h2
  unfold Packing.avg wθ
  simp only [e]
  rw [h1]
  simp only [expect_D_fin hδ hR]
  rw [← sum_mul, h2, one_mul]

theorem hw (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (ω : Fin L → Fin Pa.nR) : 0 ≤ wθ L Pa.δK ω :=
  wθ_nonneg hδ hR ω

theorem hw1 (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) : ∑ ω : Fin L → Fin Pa.nR, wθ L Pa.δK ω = 1 :=
  sum_wθ hδ hR

/-- **Each boundary term at the chosen shifts is at most `m` times its average over the shifts**
(segment `l+1`, any history `h`). -/
theorem Obj_shift_le (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (hC : 0 ≤ Pa.Cc) (ω : Fin L → Fin Pa.nR)
    (l : ℕ) (h : C × List (SegRec N)) (i : Fin m) :
    Obj (choiceFam I Pa κs Jt L ω) ((choiceFam I Pa κs Jt L ω).RecF l) (κs i) Jt l h
        (shF I Pa κs Jt L ω l h) ≤
      m * ((∑ a, Obj (choiceFam I Pa κs Jt L ω) ((choiceFam I Pa κs Jt L ω).RecF l) (κs i) Jt l h a) /
        ((2 : ℝ) ^ Pa.J) ^ 2) := by
  rw [shF_eq_cho]
  unfold cho chooseP
  have := pick_le
    (fun i a => Obj (choiceFam I Pa κs Jt L ω) ((choiceFam I Pa κs Jt L ω).RecF l) (κs i) Jt l h a)
    (fun i a => Obj_nonneg _ _ _ _ _ _ _ hδ hR hC) i
  have hcard : (Fintype.card (Fin (2 ^ (choiceFam I Pa κs Jt L ω).J) ×
      Fin (2 ^ (choiceFam I Pa κs Jt L ω).J)) : ℝ) = ((2 : ℝ) ^ Pa.J) ^ 2 := by
    show (Fintype.card (Fin (2 ^ Pa.J) × Fin (2 ^ Pa.J)) : ℝ) = _
    simp [Fintype.card_prod, Fintype.card_fin, sq]
  rw [hcard] at this
  exact this

/-- Regrouping a sum over flags by their histories. -/
theorem regroup {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (P : α → Prop)
    [DecidablePred P] (μ : α → ℝ) (Y : α → β → ℝ) :
    ∑ b ∈ univ.image f, ∑ a, μ a * (if f a = b ∧ P a then Y a b else 0) =
      ∑ a, μ a * (if P a then Y a (f a) else 0) := by
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum]
  congr 1
  by_cases hP : P a
  · rw [if_pos hP, sum_eq_single (f a)]
    · rw [if_pos ⟨rfl, hP⟩]
    · intro b _ hb
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hb h1.symm
    · intro h
      exact absurd (mem_image_of_mem f (mem_univ a)) h
  · rw [if_neg hP]
    exact sum_eq_zero fun b _ => if_neg fun h => hP h.2

/-- The flag sum of segment `l+1` with explicit records `prev`, shifts `sh` and scale `D`. -/
def Gs (π : Proc N Φ C) (prev : Fin N → C → List (SegRec N))
    (sh : C × List (SegRec N) → Fin (2 ^ π.J) × Fin (2 ^ π.J)) (κ D : ℝ) (Jt l : ℕ) : ℝ :=
  ∑ g, π.μ g * (if π.selected l g then
    Bterm π prev κ D Jt l (π.histW prev l g) (π.cell (l + 1) (π.S g))
      (π.vIdx (hρ (π.histW prev l g)) (π.cell (l + 1) (π.S g)) (π.P g)) (sh (π.histW prev l g))
      (π.P g)
    else 0)

theorem Gs_mk (th th' : ThFun N C Pa) (prev : Fin N → C → List (SegRec N))
    (sh : C × List (SegRec N) → Fin (2 ^ Pa.J) × Fin (2 ^ Pa.J)) (κ D : ℝ) (l : ℕ) :
    Gs (mk I Pa th) prev sh κ D Jt l = Gs (mk I Pa th') prev sh κ D Jt l := rfl

theorem Gs_choiceFam (ω ω' : Fin L → Fin Pa.nR) (prev : Fin N → C → List (SegRec N))
    (sh : C × List (SegRec N) → Fin (2 ^ Pa.J) × Fin (2 ^ Pa.J)) (κ D : ℝ) (l : ℕ) :
    Gs (choiceFam I Pa κs Jt L ω) prev sh κ D Jt l = Gs (choiceFam I Pa κs Jt L ω') prev sh κ D Jt l :=
  Gs_mk I Pa Jt (thF I Pa κs Jt L ω) (thF I Pa κs Jt L ω') prev sh κ D l

/-- **The boundary term of the flag `g` in segment `l+1`** of the process `π`: `Bterm` at the
actual history, end cell, strip, scale and shifts. -/
def bnd (π : Proc N Φ C) (κ : ℝ) (Jt l : ℕ) (g : Φ) : ℝ :=
  Bterm π (π.RecF l) κ (π.Dsc l g) Jt l (π.hist l g) (π.cOf l g) (π.vOf l g)
    ((π.θ l (π.hist l g)).1, (π.θ l (π.hist l g)).2.1) (π.P g)

theorem bnd_nonneg (π : Proc N Φ C) (κ : ℝ) (Jt l : ℕ) (g : Φ) (hδ : 0 < π.δK)
    (hC : 0 ≤ π.Cc) : 0 ≤ bnd π κ Jt l g :=
  Bterm_nonneg π _ _ (by unfold Proc.Dsc Proc.scale; exact (Rectangles.Dh_pos hδ _).le) hC _ _ _ _ _ _ _

/-- The flag sum of segment `l+1` of `choiceFam ω` for the scale `D_d`. -/
def Hs (κ : ℝ) (l : ℕ) (ω : Fin L → Fin Pa.nR) (d : Fin Pa.nR) : ℝ :=
  Gs (choiceFam I Pa κs Jt L ω) ((choiceFam I Pa κs Jt L ω).RecF l) (shF I Pa κs Jt L ω l)
    κ (Rectangles.Dh Pa.δK d) Jt l

theorem Hs_update (κ : ℝ) {l : ℕ} (hl : l < L) (ω : Fin L → Fin Pa.nR) (d d' : Fin Pa.nR) :
    Hs I Pa κs Jt L κ l (Function.update ω ⟨l, hl⟩ d') d = Hs I Pa κs Jt L κ l ω d := by
  unfold Hs
  rw [Gs_choiceFam I Pa κs Jt L (Function.update ω ⟨l, hl⟩ d') ω, RecF_update I Pa κs Jt L ω hl d',
    shF_update I Pa κs Jt L ω hl d']

theorem sum_bnd_eq_Hs (κ : ℝ) {l : ℕ} (hl : l < L) (ω : Fin L → Fin Pa.nR) :
    ∑ g, I.μ g * (if (choiceFam I Pa κs Jt L ω).selected l g then
      bnd (choiceFam I Pa κs Jt L ω) κ Jt l g else 0) = Hs I Pa κs Jt L κ l ω (ω ⟨l, hl⟩) := by
  have hD : ∀ g, (choiceFam I Pa κs Jt L ω).Dsc l g = Rectangles.Dh Pa.δK (ω ⟨l, hl⟩) := by
    intro g; rw [Dsc_choiceFam, scl_of_lt _ hl]
  unfold Hs Gs bnd shF
  simp only [hD]
  rfl

theorem sum_prD_Hs (κ : ℝ) (l : ℕ) (ω : Fin L → Fin Pa.nR) :
    ∑ d : Fin Pa.nR, Rectangles.prD Pa.δK Pa.nR d * Hs I Pa κs Jt L κ l ω d =
      ∑ h ∈ univ.image ((choiceFam I Pa κs Jt L ω).histW ((choiceFam I Pa κs Jt L ω).RecF l) l),
        Obj (choiceFam I Pa κs Jt L ω) ((choiceFam I Pa κs Jt L ω).RecF l) κ Jt l h
          (shF I Pa κs Jt L ω l h) := by
  have hO : ∀ h, Obj (choiceFam I Pa κs Jt L ω) ((choiceFam I Pa κs Jt L ω).RecF l) κ Jt l h
      (shF I Pa κs Jt L ω l h) = ∑ g, (choiceFam I Pa κs Jt L ω).μ g *
        (if (choiceFam I Pa κs Jt L ω).histW ((choiceFam I Pa κs Jt L ω).RecF l) l g = h ∧
          (choiceFam I Pa κs Jt L ω).selected l g then
          ∑ d : Fin Pa.nR, Rectangles.prD Pa.δK Pa.nR d *
            Bterm (choiceFam I Pa κs Jt L ω) ((choiceFam I Pa κs Jt L ω).RecF l) κ (Rectangles.Dh Pa.δK d) Jt l h
              ((choiceFam I Pa κs Jt L ω).cell (l + 1) ((choiceFam I Pa κs Jt L ω).S g))
              ((choiceFam I Pa κs Jt L ω).vIdx (hρ h)
                ((choiceFam I Pa κs Jt L ω).cell (l + 1) ((choiceFam I Pa κs Jt L ω).S g))
                ((choiceFam I Pa κs Jt L ω).P g))
              (shF I Pa κs Jt L ω l h) ((choiceFam I Pa κs Jt L ω).P g)
          else 0) := fun h => rfl
  simp only [hO]
  rw [regroup ((choiceFam I Pa κs Jt L ω).histW ((choiceFam I Pa κs Jt L ω).RecF l) l)
    (fun g => (choiceFam I Pa κs Jt L ω).selected l g) (choiceFam I Pa κs Jt L ω).μ
    (fun g h => ∑ d : Fin Pa.nR, Rectangles.prD Pa.δK Pa.nR d *
      Bterm (choiceFam I Pa κs Jt L ω) ((choiceFam I Pa κs Jt L ω).RecF l) κ (Rectangles.Dh Pa.δK d) Jt l h
        ((choiceFam I Pa κs Jt L ω).cell (l + 1) ((choiceFam I Pa κs Jt L ω).S g))
        ((choiceFam I Pa κs Jt L ω).vIdx (hρ h)
          ((choiceFam I Pa κs Jt L ω).cell (l + 1) ((choiceFam I Pa κs Jt L ω).S g))
          ((choiceFam I Pa κs Jt L ω).P g))
        (shF I Pa κs Jt L ω l h)
        ((choiceFam I Pa κs Jt L ω).P g))]
  unfold Hs Gs
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases hs : (choiceFam I Pa κs Jt L ω).selected l g
  · simp only [if_pos hs]
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by ring
  · simp only [if_neg hs, mul_zero, sum_const_zero]

/-- **(2.6) for the chosen shifts, one segment**: averaged over the random choice, the boundary
terms `κs i` of segment `l+1` (`l < L`) over the selected flags are at most `m K_grid D̄` times
the probability of selection. -/
theorem bnd_seg_le (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (hC : 0 ≤ Pa.Cc) (hJt : Jt ≤ Pa.J)
    (i : Fin m) (hκ0 : 0 < κs i) (hκ1 : κs i ≤ 1 / 2) {l : ℕ} (hl : l < L) :
    ∑ ω, wθ L Pa.δK ω * ∑ g, I.μ g *
        (if (choiceFam I Pa κs Jt L ω).selected l g then bnd (choiceFam I Pa κs Jt L ω) (κs i) Jt l g
          else 0) ≤
      m * Kgrid (κs i) Pa.Cc Jt Pa.J * Rectangles.Dbar Pa.δK Pa.nR *
        ∑ ω, wθ L Pa.δK ω * ∑ g, I.μ g *
          (if (choiceFam I Pa κs Jt L ω).selected l g then (1 : ℝ) else 0) := by
  have hω : ∀ ω, ∑ d : Fin Pa.nR, Rectangles.prD Pa.δK Pa.nR d * Hs I Pa κs Jt L (κs i) l ω d ≤
      m * Kgrid (κs i) Pa.Cc Jt Pa.J * Rectangles.Dbar Pa.δK Pa.nR *
        ∑ g, I.μ g * (if (choiceFam I Pa κs Jt L ω).selected l g then (1 : ℝ) else 0) := by
    intro ω
    rw [sum_prD_Hs]
    have e2 : ∀ h ∈ univ.image ((choiceFam I Pa κs Jt L ω).histW ((choiceFam I Pa κs Jt L ω).RecF l) l),
        Obj (choiceFam I Pa κs Jt L ω) ((choiceFam I Pa κs Jt L ω).RecF l) (κs i) Jt l h
          (shF I Pa κs Jt L ω l h) ≤
        m * (Kgrid (κs i) Pa.Cc Jt Pa.J * Rectangles.Dbar Pa.δK Pa.nR *
          ∑ g, (choiceFam I Pa κs Jt L ω).μ g *
            (if (choiceFam I Pa κs Jt L ω).histW ((choiceFam I Pa κs Jt L ω).RecF l) l g = h ∧
              (choiceFam I Pa κs Jt L ω).selected l g then 1 else 0)) := by
      intro h _
      refine (Obj_shift_le I Pa κs Jt L hδ hR hC ω l h i).trans ?_
      exact mul_le_mul_of_nonneg_left
        (sum_Obj_le (choiceFam I Pa κs Jt L ω) _ l h hκ0 hκ1 hJt hδ hR hC) (Nat.cast_nonneg m)
    refine (sum_le_sum e2).trans (le_of_eq ?_)
    rw [← mul_sum, ← mul_sum]
    have hr := regroup ((choiceFam I Pa κs Jt L ω).histW ((choiceFam I Pa κs Jt L ω).RecF l) l)
      (fun g => (choiceFam I Pa κs Jt L ω).selected l g) (choiceFam I Pa κs Jt L ω).μ (fun _ _ => (1 : ℝ))
    rw [hr, choiceFam_μ]
    ring
  have hinv : ∀ ω d d', Hs I Pa κs Jt L (κs i) l (Function.update ω ⟨l, hl⟩ d') d =
      Hs I Pa κs Jt L (κs i) l ω d := fun ω d d' => Hs_update I Pa κs Jt L (κs i) hl ω d d'
  calc ∑ ω, wθ L Pa.δK ω * ∑ g, I.μ g *
        (if (choiceFam I Pa κs Jt L ω).selected l g then bnd (choiceFam I Pa κs Jt L ω) (κs i) Jt l g
          else 0)
      = ∑ ω : Fin L → Fin Pa.nR, (∏ j, Rectangles.prD Pa.δK Pa.nR (ω j)) *
          Hs I Pa κs Jt L (κs i) l ω (ω ⟨l, hl⟩) := by
        simp only [sum_bnd_eq_Hs I Pa κs Jt L (κs i) hl]
        rfl
    _ = ∑ ω : Fin L → Fin Pa.nR, (∏ j, Rectangles.prD Pa.δK Pa.nR (ω j)) *
          ∑ d : Fin Pa.nR, Rectangles.prD Pa.δK Pa.nR d * Hs I Pa κs Jt L (κs i) l ω d :=
        sum_resample (fun d : Fin Pa.nR => Rectangles.prD Pa.δK Pa.nR d) (sum_prD_fin hδ hR) ⟨l, hl⟩
          (Hs I Pa κs Jt L (κs i) l) hinv
    _ ≤ ∑ ω : Fin L → Fin Pa.nR, (∏ j, Rectangles.prD Pa.δK Pa.nR (ω j)) *
          (m * Kgrid (κs i) Pa.Cc Jt Pa.J * Rectangles.Dbar Pa.δK Pa.nR *
            ∑ g, I.μ g * (if (choiceFam I Pa κs Jt L ω).selected l g then (1 : ℝ) else 0)) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω ω) (wθ_nonneg hδ hR ω)
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        unfold wθ
        ring


/-! ## 7. All segments, in the notation of `Halving/Packing.lean` -/

theorem ite_selected_choiceFam (ω : Fin L → Fin Pa.nR) (l : ℕ) (g : Φ) (a b : ℝ) :
    (if (choiceFam I Pa κs Jt L ω).selected l g then a else b) =
      (if I.sel (l + 1) (I.P g) (I.cell (l + 1) (I.S g)) = true then a else b) := by
  by_cases hs : I.sel (l + 1) (I.P g) (I.cell (l + 1) (I.S g)) = true
  · rw [if_pos hs, if_pos (show (choiceFam I Pa κs Jt L ω).selected l g from hs)]
  · rw [if_neg hs, if_neg (show ¬ (choiceFam I Pa κs Jt L ω).selected l g from hs)]

/-- **(2.6) for the chosen shifts, all segments `l < n ≤ L`**: the expected total boundary term
`κs i` over the selected segments is at most `m K_grid E Σ_selected D` (`Packing.Dsel`). -/
theorem bnd_total (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (hC : 0 ≤ Pa.Cc) (hJt : Jt ≤ Pa.J)
    (i : Fin m) (hκ0 : 0 < κs i) (hκ1 : κs i ≤ 1 / 2) {n : ℕ} (hn : n ≤ L) :
    Packing.avg (wθ L Pa.δK) (fun ω => Packing.Ex (choiceFam I Pa κs Jt L ω) (fun g =>
      ∑ l ∈ range n, if (choiceFam I Pa κs Jt L ω).selected l g then
        bnd (choiceFam I Pa κs Jt L ω) (κs i) Jt l g else 0)) ≤
    m * Kgrid (κs i) Pa.Cc Jt Pa.J *
      Packing.avg (wθ L Pa.δK) (fun ω => Packing.Dsel (choiceFam I Pa κs Jt L ω) n) := by
  set S : ℕ → ℝ := fun l => ∑ g, I.μ g *
    (if I.sel (l + 1) (I.P g) (I.cell (l + 1) (I.S g)) = true then (1 : ℝ) else 0) with hS
  have hseg : ∀ l ∈ range n, ∑ ω, wθ L Pa.δK ω * ∑ g, I.μ g *
      (if (choiceFam I Pa κs Jt L ω).selected l g then bnd (choiceFam I Pa κs Jt L ω) (κs i) Jt l g
        else 0) ≤ m * Kgrid (κs i) Pa.Cc Jt Pa.J * Rectangles.Dbar Pa.δK Pa.nR * S l := by
    intro l hl
    have hlL : l < L := lt_of_lt_of_le (mem_range.1 hl) hn
    refine (bnd_seg_le I Pa κs Jt L hδ hR hC hJt i hκ0 hκ1 hlL).trans (le_of_eq ?_)
    congr 1
    simp only [ite_selected_choiceFam I Pa κs Jt L]
    rw [← sum_mul, sum_wθ hδ hR, one_mul]
  have hL : Packing.avg (wθ L Pa.δK) (fun ω => Packing.Ex (choiceFam I Pa κs Jt L ω) (fun g =>
      ∑ l ∈ range n, if (choiceFam I Pa κs Jt L ω).selected l g then
        bnd (choiceFam I Pa κs Jt L ω) (κs i) Jt l g else 0)) =
      ∑ l ∈ range n, ∑ ω, wθ L Pa.δK ω * ∑ g, I.μ g *
        (if (choiceFam I Pa κs Jt L ω).selected l g then bnd (choiceFam I Pa κs Jt L ω) (κs i) Jt l g
          else 0) := by
    unfold Packing.avg Packing.Ex
    simp only [choiceFam_μ, mul_sum]
    rw [Finset.sum_comm (s := range n)]
    refine sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_comm (s := range n)]
  have hω0 : Nonempty (Fin L → Fin Pa.nR) := ⟨fun _ => ⟨0, hR⟩⟩
  obtain ⟨ω0⟩ := hω0
  have hD := Packing.avg_Dsel_eq (w := wθ L Pa.δK) (π := choiceFam I Pa κs Jt L) I (fun ω => rfl)
    (Rectangles.Dbar Pa.δK Pa.nR) (hDbar I Pa κs Jt L hδ hR) ω0 n
  have hN : Packing.Nsel (choiceFam I Pa κs Jt L ω0) n = ∑ l ∈ range n, S l := by
    unfold Packing.Nsel Packing.Ex
    simp only [hS, choiceFam_μ, mul_sum, ite_selected_choiceFam I Pa κs Jt L ω0]
    rw [Finset.sum_comm (s := range n)]
  rw [hL, hD, hN, mul_sum, mul_sum]
  refine sum_le_sum fun l hl => (hseg l hl).trans (le_of_eq ?_)
  ring

/-! ## 8. The form of `LowerBound.B_eq2_6` on the tree of a segment -/

/-- **The quantity bounded in (2.6) on a tree** (`LowerBound.B_eq2_6`, with `cyl` the masses of the
tree cells and `infoQ` the split information `-log₂(mass_{j+1}/mass_j)`): the information of the
levels `j < n`, truncated at `C D`, counted when the parent has mass `≥ 2^{-D}` and `near x j`. -/
def BT {X : Type*} [Fintype X] [DecidableEq X] (T : Rectangles.Tree X (ℤ × ℤ)) (near : X → ℕ → Prop)
    (n : ℕ) (C D : ℝ) : ℝ :=
  ∑ x, T.σ x * ∑ j ∈ range n, (if (2 : ℝ) ^ (-D) ≤ T.mass j x ∧ near x j then
    min (-Real.logb 2 (T.mass (j + 1) x / T.mass j x)) (C * D) else 0)

/-- **`B_eq2_6` on the tree of a segment is at most the `σ_e`-average of the boundary term**,
when `near` implies the proximity of Lemma 2.6 (within `κ` times the parent side of a boundary of
the parent or of a child, in the coordinates `zN` with the grid shift `gshift`). -/
theorem BT_le_Bterm (π : Proc N Φ C) (prev : Fin N → C → List (SegRec N)) (l : ℕ)
    (h : C × List (SegRec N)) (c : C) (v : ℤ) (p : Fin N) (hg : π.Good h c v p) {κ D : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ π.Cc) (n : ℕ) (near : {q // q ∈ π.locSet h c v} → ℕ → Prop)
    (hnear : ∀ x j, near x j → Boundary.NearBdry κ (gshift π l h) j (zN π h c v x.1)) :
    BT (π.tree prev l h c v p hg) near n π.Cc D ≤
      ∑ x, (π.tree prev l h c v p hg).σ x *
        Bterm π prev κ D n l h c v ((π.θ l h).1, (π.θ l h).2.1) x.1 := by
  unfold BT
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ((π.tree prev l h c v p hg).nonneg x)
  unfold Bterm
  refine sum_le_sum fun j _ => ?_
  have hm := tree_mass_eq π prev l h c v p hg
  set T := π.tree prev l h c v p hg
  have hct := countedTrunc_nonneg (σN_mono π prev l h c v) (σN_nonneg π prev l h c v) (κ := κ) hC hD
    (nshift (π.J + 1) (svec ((π.θ l h).1, (π.θ l h).2.1))) (zN π h c v x.1) j
  by_cases hc : (2 : ℝ) ^ (-D) ≤ T.mass j x ∧ near x j
  · rw [if_pos hc]
    have hgs : gshift π l h = nshift (π.J + 1) (svec ((π.θ l h).1, (π.θ l h).2.1)) := rfl
    unfold Boundary.countedTrunc
    rw [← hgs, ← hm j x, if_pos ⟨hc.1, hnear x j hc.2⟩]
    unfold Boundary.truncInfo
    rw [← hm j x, ← hm (j + 1) x]
    by_cases h0 : T.mass (j + 1) x = 0
    · rw [if_pos h0, h0, zero_div, Real.logb_zero, neg_zero]
      exact min_le_right _ _
    · rw [if_neg h0, ← Real.logb_inv, inv_div]
  · rw [if_neg hc]
    exact hct

theorem mem_atom_iff (π : Proc N Φ C) (l : ℕ) (g g' : Φ) :
    g' ∈ π.atom l g ↔ (π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
      π.vOf l g' = π.vOf l g) ∧ π.selected l g' := by
  rw [π.mem_atom, Proc.model_obs, π.obs32_eq]

theorem atom_congr (π : Proc N Φ C) (l : ℕ) {g g' : Φ} (h1 : π.hist l g' = π.hist l g)
    (h2 : π.cOf l g' = π.cOf l g) (h3 : π.vOf l g' = π.vOf l g) : π.atom l g' = π.atom l g := by
  unfold Proc.atom
  rw [h1, h2, h3]

/-- **`σ_e` is the conditional law of the point on the atom**: summed over the selected flags,
the `σ_e`-average of a function of the point (and of the atom) is its value at the flag's own
point. -/
theorem sum_atom (π : Proc N Φ C) (hH : π.Hyp) (l : ℕ)
    (F : C × List (SegRec N) → C → ℤ → Fin N → ℝ) :
    ∑ g, π.μ g * (if π.selected l g then
      ∑ q, (Proc.treeOf hH l g).σ q * F (π.hist l g) (π.cOf l g) (π.vOf l g) q.1 else 0) =
    ∑ g, π.μ g * (if π.selected l g then F (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)
      else 0) := by
  set μA : Φ → ℝ := fun g => ∑ g' ∈ π.atom l g, π.μ g' with hμA
  set F' : Φ → ℝ := fun g => F (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) with hF'
  have hpos : ∀ g, π.selected l g → 0 < μA g := fun g hs =>
    lt_of_lt_of_le (π.μ_pos g)
      (single_le_sum (fun g' _ => (π.μ_pos g').le) (Proc.self_mem_atom l g hs))
  have step1 : ∀ g, π.selected l g →
      ∑ q, (Proc.treeOf hH l g).σ q * F (π.hist l g) (π.cOf l g) (π.vOf l g) q.1 =
        (∑ g' ∈ π.atom l g, π.μ g' * F' g') / μA g := by
    intro g hs
    have e1 : ∀ q : {q // q ∈ π.locOf l g},
        (Proc.treeOf hH l g).σ q * F (π.hist l g) (π.cOf l g) (π.vOf l g) q.1 =
          (∑ g' ∈ (π.atom l g).filter (fun g' => π.P g' = q.1), π.μ g' * F' g') / μA g := by
      intro q
      rw [Proc.sigmaE_eq hH l g hs q, div_mul_eq_mul_div, sum_mul]
      congr 1
      refine sum_congr rfl fun g' hg' => ?_
      obtain ⟨hga, hP⟩ := mem_filter.1 hg'
      obtain ⟨⟨h1, h2, h3⟩, -⟩ := (mem_atom_iff π l g g').1 hga
      rw [hF']
      simp only
      rw [h1, h2, h3, hP]
    rw [sum_congr rfl fun q _ => e1 q, ← sum_div]
    congr 1
    rw [Finset.sum_coe_sort (π.locOf l g)
      (fun p => ∑ g' ∈ (π.atom l g).filter (fun g' => π.P g' = p), π.μ g' * F' g')]
    exact sum_fiberwise_of_maps_to (fun g' hg' => Proc.atom_sub_loc hH l g g' hg') _
  set c : Φ → Φ → ℝ := fun g g' =>
    if π.selected l g ∧ g' ∈ π.atom l g then π.μ g * (π.μ g' * F' g') / μA g else 0 with hc
  have hA : ∀ g, π.μ g * (if π.selected l g then
      ∑ q, (Proc.treeOf hH l g).σ q * F (π.hist l g) (π.cOf l g) (π.vOf l g) q.1 else 0) =
      ∑ g', c g g' := by
    intro g
    by_cases hs : π.selected l g
    · rw [if_pos hs, step1 g hs]
      simp only [hc, hs, true_and]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_div_assoc', mul_sum, sum_div]
    · rw [if_neg hs, mul_zero]
      symm
      exact sum_eq_zero fun g' _ => by rw [hc]; simp only [hs, false_and, if_false]
  have hB : ∀ g', ∑ g, c g g' = π.μ g' * (if π.selected l g' then F' g' else 0) := by
    intro g'
    by_cases hs : π.selected l g'
    · rw [if_pos hs]
      have e : ∀ g, c g g' = if g ∈ π.atom l g' then π.μ g * (π.μ g' * F' g') / μA g' else 0 := by
        intro g
        rw [hc]
        by_cases hm : g ∈ π.atom l g'
        · obtain ⟨⟨h1, h2, h3⟩, hsg⟩ := (mem_atom_iff π l g' g).1 hm
          have hm' : g' ∈ π.atom l g := (mem_atom_iff π l g g').2
            ⟨⟨h1.symm, h2.symm, h3.symm⟩, hs⟩
          have hA' : μA g = μA g' := by
            rw [hμA]; simp only; rw [atom_congr π l h1 h2 h3]
          simp only [if_pos (And.intro hsg hm'), if_pos hm, hA']
        · have : ¬ (π.selected l g ∧ g' ∈ π.atom l g) := by
            rintro ⟨hsg, hm'⟩
            obtain ⟨⟨h1, h2, h3⟩, -⟩ := (mem_atom_iff π l g g').1 hm'
            exact hm ((mem_atom_iff π l g' g).2 ⟨⟨h1.symm, h2.symm, h3.symm⟩, hsg⟩)
          simp only [if_neg this, if_neg hm]
      simp only [e]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div, ← sum_mul]
      have hp := hpos g' hs
      have hμ : ∑ g ∈ π.atom l g', π.μ g = μA g' := rfl
      rw [hμ, mul_div_cancel_left₀ _ hp.ne']
    · rw [if_neg hs, mul_zero]
      refine sum_eq_zero fun g _ => ?_
      rw [hc]
      have : ¬ (π.selected l g ∧ g' ∈ π.atom l g) := fun h =>
        hs ((mem_atom_iff π l g g').1 h.2).2
      simp only [if_neg this]
  rw [sum_congr rfl fun g _ => hA g, sum_comm]
  exact sum_congr rfl fun g' _ => hB g'

/-- **(2.6) in the form of `LowerBound.B_eq2_6`, one segment**: for any `near` implying the proximity
of Lemma 2.6 (`κs i`) on the trees of the selected segments `l+1` (`l < L`), the expected
`B_eq2_6` (`BT` on `Proc.treeOf`, levels `< Jt`, truncation `C D` with the segment's scale) is
at most `m K_grid D̄` times the probability of selection. -/
theorem BT_seg_le (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (hC : 0 ≤ Pa.Cc) (hJt : Jt ≤ Pa.J)
    (i : Fin m) (hκ0 : 0 < κs i) (hκ1 : κs i ≤ 1 / 2) {l : ℕ} (hl : l < L)
    (hH : ∀ ω, (choiceFam I Pa κs Jt L ω).Hyp)
    (near : (Fin L → Fin Pa.nR) → Φ → Fin N → ℕ → Prop)
    (hnear : ∀ ω g, (choiceFam I Pa κs Jt L ω).selected l g → ∀ p j, near ω g p j →
      Boundary.NearBdry (κs i) (gshift (choiceFam I Pa κs Jt L ω) l ((choiceFam I Pa κs Jt L ω).hist l g)) j
        (zN (choiceFam I Pa κs Jt L ω) ((choiceFam I Pa κs Jt L ω).hist l g) ((choiceFam I Pa κs Jt L ω).cOf l g)
          ((choiceFam I Pa κs Jt L ω).vOf l g) p)) :
    ∑ ω, wθ L Pa.δK ω * ∑ g, I.μ g * (if (choiceFam I Pa κs Jt L ω).selected l g then
      BT (Proc.treeOf (hH ω) l g) (fun x j => near ω g x.1 j) Jt Pa.Cc
        ((choiceFam I Pa κs Jt L ω).Dsc l g) else 0) ≤
      m * Kgrid (κs i) Pa.Cc Jt Pa.J * Rectangles.Dbar Pa.δK Pa.nR *
        ∑ ω, wθ L Pa.δK ω * ∑ g, I.μ g *
          (if (choiceFam I Pa κs Jt L ω).selected l g then (1 : ℝ) else 0) := by
  refine le_trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (wθ_nonneg hδ hR ω))
    (bnd_seg_le I Pa κs Jt L hδ hR hC hJt i hκ0 hκ1 hl)
  set π := choiceFam I Pa κs Jt L ω
  have hsa := sum_atom π (hH ω) l (fun h c v p => Bterm π (π.RecF l) (κs i) (π.scale l h) Jt l h c v
    ((π.θ l h).1, (π.θ l h).2.1) p)
  refine le_trans ?_ (le_of_eq hsa)
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (π.μ_pos g).le
  by_cases hs : π.selected l g
  · rw [if_pos hs, if_pos hs]
    exact BT_le_Bterm π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)
      (Proc.good_of_flag (hH ω) l g) (by unfold Proc.Dsc Proc.scale; exact (Rectangles.Dh_pos hδ _).le)
      hC Jt _ (fun x j hx => hnear ω g hs x.1 j hx)
  · rw [if_neg hs, if_neg hs]

/-! ## 9. Proximity to a midline -/

/-- Within `κ` times the side of the level-`j` cell of its midline in some coordinate (a boundary
of the children) is proximity in the sense of Lemma 2.6. -/
theorem nearBdry_of_mid {k : ℕ} {κ : ℝ} (ω z : Fin k → ℝ) (j : ℕ) (c : Fin k)
    (h : |(z c - ω c) - ((⌊(z c - ω c) * 2 ^ j⌋ : ℝ) + 1 / 2) / 2 ^ j| ≤ κ / 2 ^ j) :
    Boundary.NearBdry κ ω j z := by
  right
  refine ⟨c, ?_⟩
  set t := z c - ω c with ht
  set f := ⌊t * 2 ^ j⌋ with hf
  have hhalf : f = ⌊t * 2 ^ (j + 1)⌋ / 2 := by
    rw [hf, mul_comm, mul_comm t]
    exact Rectangles.floor_half t j
  have hgf : ⌊t * 2 ^ (j + 1)⌋ = 2 * f ∨ ⌊t * 2 ^ (j + 1)⌋ = 2 * f + 1 := by omega
  have hlo : Boundary.lo ω (j + 1) z c = ω c + (⌊t * 2 ^ (j + 1)⌋ : ℝ) / 2 ^ (j + 1) := rfl
  have e2 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  obtain ⟨hab1, hab2⟩ := abs_le.1 h
  rw [hlo]
  rcases hgf with e | e
  · right
    rw [e, e2]
    push_cast
    have : ω c + 2 * (f : ℝ) / (2 * 2 ^ j) + 1 / (2 * 2 ^ j) - z c =
        -((z c - ω c) - ((f : ℝ) + 1 / 2) / 2 ^ j) := by field_simp; ring
    rw [this]
    linarith
  · left
    rw [e, e2]
    push_cast
    have : z c - (ω c + (2 * (f : ℝ) + 1) / (2 * 2 ^ j)) =
        (z c - ω c) - ((f : ℝ) + 1 / 2) / 2 ^ j := by field_simp; ring
    rw [this]
    linarith

theorem zN_sub_gshift_x (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (p : Fin N) (hW : 0 < rootW h) :
    zN π h c v p 0 - gshift π l h 0 = (π.x p - π.rootX l h) / rootW h := by
  have hρ0 : hρ h ≠ 0 := by
    unfold rootW at hW; intro h0; rw [h0] at hW; simp at hW
  simp only [zN, gshift, nshift, svec, Proc.rootX, rootW, frac, Matrix.cons_val_zero]
  field_simp
  ring

theorem zN_sub_gshift_y (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (p : Fin N) (hH : 0 < π.rootH h c) :
    zN π h c v p 1 - gshift π l h 1 = (π.sy c p - π.rootY l h c v) / π.rootH h c := by
  have hs : π.sh (hρ h) c ≠ 0 := by
    unfold Proc.rootH at hH; intro h0; rw [h0] at hH; simp at hH
  simp only [zN, gshift, nshift, svec, Proc.rootY, Proc.rootH, frac, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.head_cons]
  field_simp
  ring

/-- The abscissa within `κ` times the side of `X_j` of its midline (the first discard in the proof
of Proposition 6.2, `x` measured in units of the root width from the root's left end). -/
theorem nearBdry_of_xmid (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (p : Fin N) (hW : 0 < rootW h) (j : ℕ) {κ : ℝ}
    (hx : |(π.x p - π.rootX l h) / rootW h -
      (⌊(2 : ℝ) ^ j * ((π.x p - π.rootX l h) / rootW h)⌋ / 2 ^ j + 1 / 2 ^ (j + 1))| ≤ κ / 2 ^ j) :
    Boundary.NearBdry κ (gshift π l h) j (zN π h c v p) := by
  apply nearBdry_of_mid _ _ j 0
  rw [zN_sub_gshift_x π l h c v p hW, mul_comm _ ((2 : ℝ) ^ j)]
  have e : ((⌊(2 : ℝ) ^ j * ((π.x p - π.rootX l h) / rootW h)⌋ : ℝ) + 1 / 2) / 2 ^ j =
      ⌊(2 : ℝ) ^ j * ((π.x p - π.rootX l h) / rootW h)⌋ / 2 ^ j + 1 / 2 ^ (j + 1) := by
    rw [pow_succ]; field_simp
  rw [e]
  exact hx

/-- The sheared ordinate within `κ` times the height of `Q_j` of its midline (Lemma 5.3, units of
the root height from the root's lower end). -/
theorem nearBdry_of_ymid (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (p : Fin N) (hH : 0 < π.rootH h c) (j : ℕ) {κ : ℝ}
    (hy : |(π.sy c p - π.rootY l h c v) / π.rootH h c -
      (⌊(2 : ℝ) ^ j * ((π.sy c p - π.rootY l h c v) / π.rootH h c)⌋ / 2 ^ j + 1 / 2 ^ (j + 1))| ≤
        κ / 2 ^ j) :
    Boundary.NearBdry κ (gshift π l h) j (zN π h c v p) := by
  apply nearBdry_of_mid _ _ j 1
  rw [zN_sub_gshift_y π l h c v p hH, mul_comm _ ((2 : ℝ) ^ j)]
  have e : ((⌊(2 : ℝ) ^ j * ((π.sy c p - π.rootY l h c v) / π.rootH h c)⌋ : ℝ) + 1 / 2) / 2 ^ j =
      ⌊(2 : ℝ) ^ j * ((π.sy c p - π.rootY l h c v) / π.rootH h c)⌋ / 2 ^ j + 1 / 2 ^ (j + 1) := by
    rw [pow_succ]; field_simp
  rw [e]
  exact hy

/-- The abscissa within `κ` times the side of its level-`j` cell of the cell's midline (actual
coordinates) is proximity in the sense of Lemma 2.6. -/
theorem nearBdry_of_xcell (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (j : ℕ) (p : Fin N) (hW : 0 < rootW h) (hH : 0 < π.rootH h c) {κ : ℝ}
    (hx : |π.x p - (π.rootX l h + (((π.cellAt l h c v j p).1 : ℝ) + 1 / 2) * (rootW h / 2 ^ j))| ≤
      κ * (rootW h / 2 ^ j)) :
    Boundary.NearBdry κ (gshift π l h) j (zN π h c v p) := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  apply nearBdry_of_mid _ _ j 0
  rw [cellAt_eq π l h c v j p hW hH] at hx
  simp only [] at hx
  unfold Boundary.cellIdx at hx
  rw [zN_sub_gshift_x π l h c v p hW] at hx ⊢
  set t := (π.x p - π.rootX l h) / rootW h with ht
  have e : π.x p - (π.rootX l h + ((⌊t * 2 ^ j⌋ : ℝ) + 1 / 2) * (rootW h / 2 ^ j)) =
      rootW h * (t - ((⌊t * 2 ^ j⌋ : ℝ) + 1 / 2) / 2 ^ j) := by
    rw [ht]; field_simp; ring
  rw [e, abs_mul, abs_of_pos hW] at hx
  rw [show κ * (rootW h / 2 ^ j) = rootW h * (κ / 2 ^ j) by ring] at hx
  exact le_of_mul_le_mul_left hx hW

/-- The sheared ordinate within `κ` times the height of its level-`j` cell of the cell's midline
(actual coordinates; Lemma 5.3 with `κ = 2/A`) is proximity in the sense of Lemma 2.6. -/
theorem nearBdry_of_ycell (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (j : ℕ) (p : Fin N) (hW : 0 < rootW h) (hH : 0 < π.rootH h c) {κ : ℝ}
    (hy : |π.sy c p - (π.rootY l h c v + (((π.cellAt l h c v j p).2 : ℝ) + 1 / 2) *
      (π.rootH h c / 2 ^ j))| ≤ κ * (π.rootH h c / 2 ^ j)) :
    Boundary.NearBdry κ (gshift π l h) j (zN π h c v p) := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  apply nearBdry_of_mid _ _ j 1
  rw [cellAt_eq π l h c v j p hW hH] at hy
  simp only [] at hy
  unfold Boundary.cellIdx at hy
  rw [zN_sub_gshift_y π l h c v p hH] at hy ⊢
  set t := (π.sy c p - π.rootY l h c v) / π.rootH h c with ht
  have e : π.sy c p - (π.rootY l h c v + ((⌊t * 2 ^ j⌋ : ℝ) + 1 / 2) * (π.rootH h c / 2 ^ j)) =
      π.rootH h c * (t - ((⌊t * 2 ^ j⌋ : ℝ) + 1 / 2) / 2 ^ j) := by
    rw [ht]; field_simp; ring
  rw [e, abs_mul, abs_of_pos hH] at hy
  rw [show κ * (π.rootH h c / 2 ^ j) = π.rootH h c * (κ / 2 ^ j) by ring] at hy
  exact le_of_mul_le_mul_left hy hH

/-- **The midline flag of a leaf of information `> C D`** (`Proc.farB`, §6.1): if `P` is not
farther than `κ` times the sides from both midlines of its level-`j` cell, it is near a boundary
in the sense of Lemma 2.6 with `κ = π.κ`. -/
theorem nearBdry_of_farB (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (j : ℕ) (p : Fin N) (hW : 0 < rootW h) (hH : 0 < π.rootH h c)
    (hf : π.farB l h c v j p = false) :
    Boundary.NearBdry π.κ (gshift π l h) j (zN π h c v p) := by
  unfold Proc.farB at hf
  rw [decide_eq_false_iff_not, not_and_or] at hf
  rcases hf with hx | hy
  · exact nearBdry_of_xcell π l h c v j p hW hH (not_lt.1 hx)
  · exact nearBdry_of_ycell π l h c v j p hW hH (not_lt.1 hy)

end Construction

/-! ## 10. `LowerBound.B_eq2_6` on the tree of a segment -/

section PartGForm

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-- **The child choices along the tree of a segment** (the `path` of `LowerBound.B_eq2_6`): the
parities of the horizontal and vertical indices of the cell of the next level. -/
def tpath (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (x : {q // q ∈ π.locSet h c v}) (j : ℕ) : Bool × Bool :=
  (decide ((π.cellAt l h c v (j + 1) x.1).1 % 2 = 1),
    decide ((π.cellAt l h c v (j + 1) x.1).2 % 2 = 1))

theorem cellAt_half (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (j : ℕ)
    (p : Fin N) :
    (π.cellAt l h c v j p).1 = (π.cellAt l h c v (j + 1) p).1 / 2 ∧
      (π.cellAt l h c v j p).2 = (π.cellAt l h c v (j + 1) p).2 / 2 := by
  have e : ∀ (u : ℝ) (w : ℝ), ⌊(2 : ℝ) ^ j * u / w⌋ = ⌊(2 : ℝ) ^ (j + 1) * u / w⌋ / 2 := by
    intro u w
    rw [mul_div_assoc, mul_div_assoc]
    exact Rectangles.floor_half _ j
  unfold Proc.cellAt Rectangles.dyadicCell
  exact ⟨e _ _, e _ _⟩

theorem cellAt_succ_eq_iff (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (j : ℕ) (p q : Fin N) :
    π.cellAt l h c v (j + 1) p = π.cellAt l h c v (j + 1) q ↔
      π.cellAt l h c v j p = π.cellAt l h c v j q ∧
        (π.cellAt l h c v (j + 1) p).1 % 2 = (π.cellAt l h c v (j + 1) q).1 % 2 ∧
        (π.cellAt l h c v (j + 1) p).2 % 2 = (π.cellAt l h c v (j + 1) q).2 % 2 := by
  obtain ⟨hp1, hp2⟩ := cellAt_half π l h c v j p
  obtain ⟨hq1, hq2⟩ := cellAt_half π l h c v j q
  constructor
  · intro e
    refine ⟨?_, by rw [e], by rw [e]⟩
    rw [Prod.ext_iff, hp1, hp2, hq1, hq2, e]
    exact ⟨rfl, rfl⟩
  · rintro ⟨e, e1, e2⟩
    rw [Prod.ext_iff] at e ⊢
    rw [hp1, hq1, hp2, hq2] at e
    obtain ⟨e3, e4⟩ := e
    constructor <;> omega

theorem emod_two_eq_of_iff {a b : ℤ} (hab : a % 2 = 1 ↔ b % 2 = 1) : a % 2 = b % 2 := by
  have ha := Int.emod_two_eq_zero_or_one a
  have hb := Int.emod_two_eq_zero_or_one b
  by_cases h1 : a % 2 = 1
  · rw [h1, hab.1 h1]
  · have h2 : ¬ b % 2 = 1 := fun h => h1 (hab.2 h)
    omega

/-- The words of child choices of two points agree up to level `j` iff their level-`j` cells do. -/
theorem pre_tpath_iff (π : Proc N Φ C) (prev : Fin N → C → List (SegRec N)) (l : ℕ)
    (h : C × List (SegRec N)) (c : C) (v : ℤ) (p : Fin N) (hg : π.Good h c v p)
    (x y : {q // q ∈ π.locSet h c v}) : ∀ j,
    LowerBound.pre (tpath π l h c v) y j = LowerBound.pre (tpath π l h c v) x j ↔
      π.cellAt l h c v j y.1 = π.cellAt l h c v j x.1
  | 0 => by
    simp only [LowerBound.pre, true_iff]
    exact (π.tree prev l h c v p hg).root y x
  | j + 1 => by
    rw [LowerBound.pre_succ, LowerBound.pre_succ]
    constructor
    · intro hh
      obtain ⟨h1, h2⟩ := List.append_inj hh (by simp)
      have h1' := (pre_tpath_iff π prev l h c v p hg x y j).1 h1
      have h2' : tpath π l h c v y j = tpath π l h c v x j := List.singleton_inj.1 h2
      unfold tpath at h2'
      simp only [Prod.mk.injEq, decide_eq_decide] at h2'
      rw [cellAt_succ_eq_iff]
      exact ⟨h1', emod_two_eq_of_iff h2'.1, emod_two_eq_of_iff h2'.2⟩
    · intro hh
      rw [cellAt_succ_eq_iff] at hh
      obtain ⟨h1, h2, h3⟩ := hh
      rw [(pre_tpath_iff π prev l h c v p hg x y j).2 h1]
      unfold tpath
      rw [h2, h3]

/-- `LowerBound.cyl` along `tpath` is the mass of the tree cell. -/
theorem cyl_tpath (π : Proc N Φ C) (prev : Fin N → C → List (SegRec N)) (l : ℕ)
    (h : C × List (SegRec N)) (c : C) (v : ℤ) (p : Fin N) (hg : π.Good h c v p)
    (x : {q // q ∈ π.locSet h c v}) (j : ℕ) :
    LowerBound.cyl (tpath π l h c v) (π.tree prev l h c v p hg).σ (LowerBound.pre (tpath π l h c v) x j) =
      (π.tree prev l h c v p hg).mass j x := by
  unfold LowerBound.cyl Rectangles.Tree.mass Rectangles.Tree.node
  rw [LowerBound.pre_length]
  apply sum_congr _ (fun _ _ => rfl)
  ext y
  simp only [mem_filter, mem_univ, true_and]
  exact pre_tpath_iff π prev l h c v p hg x y j

/-- **`LowerBound.B_eq2_6` on the tree of a segment is `BT`** (path `tpath`, `σ = σ_e`). -/
theorem B_eq2_6_eq_BT (π : Proc N Φ C) (prev : Fin N → C → List (SegRec N)) (l : ℕ)
    (h : C × List (SegRec N)) (c : C) (v : ℤ) (p : Fin N) (hg : π.Good h c v p)
    (near : {q // q ∈ π.locSet h c v} → ℕ → Prop) (n : ℕ) (C' D : ℝ) :
    LowerBound.B_eq2_6 (π.tree prev l h c v p hg).σ (tpath π l h c v) near n C' D =
      BT (π.tree prev l h c v p hg) near n C' D := by
  unfold LowerBound.B_eq2_6 BT LowerBound.infoQ
  refine sum_congr rfl fun x _ => ?_
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [cyl_tpath]

end PartGForm

end Choices
end Halving
