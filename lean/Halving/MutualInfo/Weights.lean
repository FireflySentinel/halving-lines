module

public import Halving.MutualInfo.Info
public import Halving.MutualInfo.Numeric

/-!
# §6.3: horizontal sampling and pairing

The scale `D` is drawn from the scale distribution of §6.1 (`Dsc, piSc, Zsc, Dbar` in `Halving.MutualInfo.Numeric`).  Weights are
attached to the horizontal positions `j` of the spatial tree; `u_j = log₂(1/p_x)` is (5.5).

* `bad_weight_le`: a bad event not depending on the scale, with expected number of occurrences
  `b_*`, carries horizontal weight at most `C D̄ b_*` (the weight of one segment and flag is at most
  `C D`).
* `horizontal_info_le_leaf`: the horizontal informations `u_j` along a path sum to at most the
  information of the leaf, hence at most `C D` for a usual leaf.
* The second exclusion in the proof of Proposition 6.2 (`prop6_2_px_sum`, `prop6_2_px_small`): the weight on the side whose conditional probability exceeds
  `1 - λ_x` is at most `(D + C D) / (ln 2 · log₂(1/λ_x))` per unit mass; this is an arbitrarily
  small multiple of `D` once `λ_x` is small.
* The third exclusion, (6.6) (`binary_label_tail` together with `tail_bound_logb`, `markov_weighted` and
  `eq6_6_fraction`): the three tail events.
* The two densities relative to `σ`: the origin end (proof of Proposition 6.2) is `origin_density` (at most `2C/Z`), the
  end of the second flag is `secondFlag_density` (at most `1/ln 2`, with no inverse label probability);
  `avg_counted_le` is the averaging over `D` used there.
* Pairing (first exclusion in the proof of Proposition 6.2, second flag): `secondFlag_sep_x` (the point is at distance at least
  `κ_x 2^{-j}` from the line `x_j + 2^{-j-1}` separating the two children of `X_j`), `secondFlag_sep`,
  `fine_cells_sep` (with `2^{1-r} ≤ κ_x/2` the fine cells are at distance `≥ κ_x/2`), `pair_close`.
* The lower bound for both horizontal children (proof of Proposition 6.2) is `child_lower`.
-/

@[expose] public section

namespace Halving.MutualInfo

open Finset Real

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
variable {β : Type*} [DecidableEq β]

section Scale

/-- A bad event that does not depend on the scale `D`: if the weight of a segment at scale `D_h`
is at most `C D_h`, the weight carried by the bad occurrences is at most `C D̄` times their
expected number. -/
theorem bad_weight_le (hμ : ∀ ω, 0 ≤ μ ω) {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) {C : ℝ}
    {ι : Type*} (segs : Finset ι) (bad : ι → Ω → Prop) [∀ l, DecidablePred (bad l)]
    (w : ι → ℕ → Ω → ℝ) (hw : ∀ l ∈ segs, ∀ h ∈ range R, ∀ ω, w l h ω ≤ C * Dsc a h) :
    ∑ ω, μ ω * ∑ l ∈ segs, (if bad l ω then ∑ h ∈ range R, piSc a R h * w l h ω else 0) ≤
      C * Dbar a R * ∑ ω, μ ω * ∑ l ∈ segs, (if bad l ω then (1:ℝ) else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  have h1 : ∑ l ∈ segs, (if bad l ω then ∑ h ∈ range R, piSc a R h * w l h ω else 0) ≤
      ∑ l ∈ segs, (if bad l ω then C * Dbar a R else 0) := by
    refine Finset.sum_le_sum fun l hl => ?_
    split_ifs
    · exact mean_le_of_le_mul_Dsc ha hR (w l · ω) (fun h hh => hw l hl h hh ω)
    · exact le_rfl
  calc μ ω * ∑ l ∈ segs, (if bad l ω then ∑ h ∈ range R, piSc a R h * w l h ω else 0)
      ≤ μ ω * ∑ l ∈ segs, (if bad l ω then C * Dbar a R else 0) :=
        mul_le_mul_of_nonneg_left h1 (hμ ω)
    _ = C * Dbar a R * (μ ω * ∑ l ∈ segs, (if bad l ω then (1:ℝ) else 0)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring

/-- Averaging over the scale only decreases a weight that is counted at some scales. -/
theorem avg_counted_le {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) {u : ℝ} (hu : 0 ≤ u)
    (cnt : ℕ → Prop) [DecidablePred cnt] :
    ∑ h ∈ range R, piSc a R h * (if cnt h then u else 0) ≤ u := by
  have hpi : ∀ h, 0 ≤ piSc a R h := fun h =>
    one_div_nonneg.2 (mul_nonneg (Zsc_pos ha hR).le (Dsc_pos ha h).le)
  calc ∑ h ∈ range R, piSc a R h * (if cnt h then u else 0) ≤ ∑ h ∈ range R, piSc a R h * u :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (by split_ifs <;> simp [hu])
          (hpi h)
    _ = u := by rw [← Finset.sum_mul, sum_piSc ha hR, one_mul]

end Scale

section SecondFlag

/-- **The end of the second flag.**  In a mother cell (under a fixed label `e`) the horizontal child `B` has
mass `s_B` and the other child `B'` mass `s_{B'}`, so `u_j = log₂((s_B + s_{B'})/s_B)` on `B`.  The
flags `f ∈ B` carry weights `w f ≤ σ(f) u_j` (after averaging over `D` and any filtering), and each
sends its weight to `B'` in proportion to `σ`.  A point of `B'` of mass `σ_ω` then receives at most
`σ_ω / ln 2`. -/
theorem secondFlag_density {ι : Type*} (s : Finset ι) (σf w : ι → ℝ) {sB sB' σω : ℝ}
    (hsB : 0 < sB) (hsB' : 0 < sB') (hσω : 0 ≤ σω) (hσ : ∑ f ∈ s, σf f ≤ sB)
    (hw : ∀ f ∈ s, w f ≤ σf f * logb 2 ((sB + sB') / sB)) :
    (∑ f ∈ s, w f) * σω / sB' ≤ σω / log 2 := by
  set L := logb 2 ((sB + sB') / sB) with hLdef
  set p := sB / (sB + sB') with hpdef
  have hsum : 0 < sB + sB' := by linarith
  have hp0 : 0 < p := div_pos hsB hsum
  have hp1 : p < 1 := (div_lt_one hsum).2 (by linarith)
  have hL : 0 ≤ L := logb_nonneg (by norm_num) ((one_le_div hsB).2 (by linarith))
  have h1 : ∑ f ∈ s, w f ≤ sB * L := by
    calc ∑ f ∈ s, w f ≤ ∑ f ∈ s, σf f * L := Finset.sum_le_sum hw
      _ = (∑ f ∈ s, σf f) * L := by rw [Finset.sum_mul]
      _ ≤ sB * L := mul_le_mul_of_nonneg_right hσ hL
  have h2 : sB * L / sB' = p * logb 2 (1 / p) / (1 - p) := by
    have e1 : 1 / p = (sB + sB') / sB := by rw [hpdef, one_div_div]
    have e2 : 1 - p = sB' / (sB + sB') := by
      rw [hpdef]; field_simp; ring
    rw [e1, e2, hLdef, hpdef]
    field_simp
  have h3 := secondFlag_factor hp0 hp1
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  calc (∑ f ∈ s, w f) * σω / sB' ≤ sB * L * σω / sB' :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hσω) hsB'.le
    _ = (sB * L / sB') * σω := by ring
    _ ≤ (1 / log 2) * σω := by rw [h2]; exact mul_le_mul_of_nonneg_right h3 hσω
    _ = σω / log 2 := by ring

end SecondFlag

section Path

/-- Along a path, the information up to the first time the cumulative information exceeds
`D`, each step truncated at `c`, sums to at most `D + c`. -/
theorem truncated_path_sum (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i) {D c : ℝ} (hD : 0 ≤ D)
    (hc : 0 ≤ c) (n : ℕ) :
    ∑ j ∈ range n, (if ∑ i ∈ range j, s i ≤ D then min (s j) c else 0) ≤ D + c := by
  have key : ∀ n, ∑ j ∈ range n, (if ∑ i ∈ range j, s i ≤ D then min (s j) c else 0) ≤ D + c ∧
      ∑ j ∈ range n, (if ∑ i ∈ range j, s i ≤ D then min (s j) c else 0) ≤ ∑ i ∈ range n, s i := by
    intro n
    induction n with
    | zero => simp; linarith
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ s]
      split_ifs with h
      · exact ⟨by linarith [min_le_right (s n) c, ih.2], by linarith [min_le_left (s n) c, ih.2]⟩
      · exact ⟨by linarith [ih.1], by linarith [ih.2, hs n]⟩
  exact (key n).1

variable (Q : ℕ → Ω → β) (Xc : ℕ → Ω → Bool)

/-- The horizontal information `u_j = log₂(1/p_x)` of (5.5) at `ω`. -/
noncomputable def hInfo (μ : Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  logb 2 (cell μ (Q j) ω / cell μ (pr (Xc j) (Q j)) ω)

theorem hInfo_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (j : ℕ) (ω : Ω) : 0 ≤ hInfo Q Xc μ j ω := by
  unfold hInfo
  rcases (cell_nonneg hμ (pr (Xc j) (Q j)) ω).eq_or_lt with h | h
  · rw [← h, div_zero, logb_zero]
  · refine logb_nonneg (by norm_num) ?_
    rw [le_div_iff₀ h, one_mul]
    exact cell_le_cell hμ (determines_pr_snd _ _) ω

/-- The horizontal informations along a path sum to at most the information of the cell reached
(in particular at most the leaf information `M ≤ C D` of a usual leaf). -/
theorem horizontal_info_le_leaf (hμ : ∀ ω, 0 ≤ μ ω)
    (hQ : ∀ j, Determines (Q (j + 1)) (pr (Xc j) (Q j))) {ω : Ω} (h : 0 < μ ω) :
    ∀ n, ∑ j ∈ range n, hInfo Q Xc μ j ω ≤ logb 2 (cell μ (Q 0) ω / cell μ (Q n) ω)
  | 0 => by
    have := cell_pos hμ (Q 0) h
    simp [div_self this.ne']
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have ih := horizontal_info_le_leaf hμ hQ h n
    have c0 := cell_pos hμ (Q 0) h
    have cn := cell_pos hμ (Q n) h
    have cv := cell_pos hμ (pr (Xc n) (Q n)) h
    have cn1 := cell_pos hμ (Q (n + 1)) h
    have hle : cell μ (Q (n + 1)) ω ≤ cell μ (pr (Xc n) (Q n)) ω := cell_le_cell hμ (hQ n) ω
    have h1 : hInfo Q Xc μ n ω ≤ logb 2 (cell μ (Q n) ω / cell μ (Q (n + 1)) ω) :=
      logb_le_logb_of_le (by norm_num) (div_pos cn cv)
        (div_le_div_of_nonneg_left cn.le cn1 hle)
    have h2 : logb 2 (cell μ (Q 0) ω / cell μ (Q n) ω) +
        logb 2 (cell μ (Q n) ω / cell μ (Q (n + 1)) ω) =
        logb 2 (cell μ (Q 0) ω / cell μ (Q (n + 1)) ω) := by
      rw [← logb_mul (div_pos c0 cn).ne' (div_pos cn cn1).ne']
      congr 1; field_simp
    linarith

end Path

section Prop6_2Px

variable (Q : ℕ → Ω → β) (Xc : ℕ → Ω → Bool)

theorem one_side_le {lam Ccut a b : ℝ} (hl0 : 0 < lam) (hl : lam < 1 / 2)
    (hcut : logb 2 (1 / lam) ≤ Ccut) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 1 - lam < a / (a + b)) :
    b / (a + b) < lam ∧ a * logb 2 ((a + b) / a) ≤
      (1 / (log 2 * logb 2 (1 / lam))) * (b * min (logb 2 ((a + b) / b)) Ccut) := by
  have hM : 0 < a + b := by
    rcases (add_nonneg ha hb).eq_or_lt with h | h
    · rw [← h, div_zero] at hh; linarith
    · exact h
  have hsum : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hM.ne']
  have hlow : b / (a + b) < lam := by linarith
  refine ⟨hlow, ?_⟩
  have hlpos : 0 < logb 2 (1 / lam) :=
    logb_pos (by norm_num) (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hl0, by linarith⟩)
  have hc0 : 0 ≤ 1 / (log 2 * logb 2 (1 / lam)) :=
    one_div_nonneg.2 (mul_nonneg (log_pos (by norm_num)).le hlpos.le)
  rcases hb.eq_or_lt with hb0 | hb0
  · rw [← hb0]; simp [div_self (show a ≠ 0 by rw [← hb0] at hM; simpa using hM.ne')]
  · have ha0 : 0 < a := by
      by_contra hc; push_neg at hc
      have : a = 0 := le_antisymm hc ha
      rw [this, zero_div] at hh; linarith
    set p := a / (a + b) with hpdef
    have hp1 : p < 1 := (div_lt_one hM).2 (by linarith)
    have key := heavy_side_le hl0 (by linarith) hh hp1 hcut
    have e1 : 1 / p = (a + b) / a := by rw [hpdef, one_div_div]
    have e2 : 1 - p = b / (a + b) := by linarith
    have e3 : 1 / (1 - p) = (a + b) / b := by rw [e2, one_div_div]
    rw [e1, e3, e2] at key
    have hmul := mul_le_mul_of_nonneg_left key hM.le
    have l1 : (a + b) * (p * logb 2 ((a + b) / a)) = a * logb 2 ((a + b) / a) := by
      rw [hpdef]; field_simp
    have l2 : (a + b) * ((1 / (log 2 * logb 2 (1 / lam))) *
        (b / (a + b) * min (logb 2 ((a + b) / b)) Ccut)) =
        (1 / (log 2 * logb 2 (1 / lam))) * (b * min (logb 2 ((a + b) / b)) Ccut) := by
      field_simp
    rw [l1, l2] at hmul
    exact hmul

/-- The second exclusion at one mother cell with horizontal children of masses `a, b`. -/
theorem two_child_le {lam Ccut a b : ℝ} (hl0 : 0 < lam) (hl : lam < 1 / 2)
    (hcut : logb 2 (1 / lam) ≤ Ccut) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (if 1 - lam < a / (a + b) then a * logb 2 ((a + b) / a) else 0) +
      (if 1 - lam < b / (a + b) then b * logb 2 ((a + b) / b) else 0) ≤
    (1 / (log 2 * logb 2 (1 / lam))) *
      ((if a / (a + b) < lam then a * min (logb 2 ((a + b) / a)) Ccut else 0) +
       (if b / (a + b) < lam then b * min (logb 2 ((a + b) / b)) Ccut else 0)) := by
  have hlpos : 0 < logb 2 (1 / lam) :=
    logb_pos (by norm_num) (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hl0, by linarith⟩)
  have hc0 : 0 ≤ 1 / (log 2 * logb 2 (1 / lam)) :=
    one_div_nonneg.2 (mul_nonneg (log_pos (by norm_num)).le hlpos.le)
  have tnn : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ (if x / (x + y) < lam then
      x * min (logb 2 ((x + y) / x)) Ccut else 0) := by
    intro x y hx hy
    split_ifs
    · refine mul_nonneg hx (le_min ?_ (by linarith))
      rcases hx.eq_or_lt with h | h
      · rw [← h]; simp
      · exact logb_nonneg (by norm_num) ((one_le_div h).2 (by linarith))
    · exact le_rfl
  have ta := tnn a b ha hb
  have tb := tnn b a hb ha
  rw [add_comm b a] at tb
  by_cases hA : 1 - lam < a / (a + b)
  · obtain ⟨hlow, hle⟩ := one_side_le hl0 hl hcut ha hb hA
    have hB : ¬ (1 - lam < b / (a + b)) := by linarith
    rw [if_pos hA, if_neg hB, add_zero, if_pos hlow]
    calc a * logb 2 ((a + b) / a) ≤ _ := hle
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc0
  · by_cases hB : 1 - lam < b / (a + b)
    · have hB' : 1 - lam < b / (b + a) := by rwa [add_comm]
      obtain ⟨hlow, hle⟩ := one_side_le hl0 hl hcut hb ha hB'
      rw [add_comm b a] at hlow hle
      rw [if_neg hA, if_pos hB, zero_add, if_pos hlow]
      calc b * logb 2 ((a + b) / b) ≤ _ := hle
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc0
    · rw [if_neg hA, if_neg hB, add_zero]
      exact mul_nonneg hc0 (add_nonneg ta tb)

theorem sum_mass_bool (A : Ω → Bool) (Z : Ω → β) (z : β) :
    mass μ (pr A Z) (true, z) + mass μ (pr A Z) (false, z) = mass μ Z z := by
  unfold mass pr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hz : Z ω = z
  · cases h : A ω <;> simp [hz, h]
  · simp [hz]

open Classical in
/-- **The second exclusion of Proposition 6.2.**  Weight on the horizontal side of conditional probability above `1 - λ`, at the
positions `j` reached before the cumulative information exceeds `D` (the mother cell still has mass
at least `2^{-D}` of the root), is at most `(D + C_cut)/(ln 2 · log₂(1/λ))` per unit mass;
`C_cut = C D` is the truncation of the information.  `Q j` are the nested rectangle cells (root
`Q 0`), `Xc j` the horizontal child taken at `j`. -/
theorem prop6_2_px_sum (hμ : ∀ ω, 0 ≤ μ ω) (hQ : ∀ j, Determines (Q (j + 1)) (pr (Xc j) (Q j)))
    (hroot : ∀ ω ω', Q 0 ω = Q 0 ω') {lam D Ccut : ℝ} (hl0 : 0 < lam) (hl : lam < 1 / 2)
    (hcut : logb 2 (1 / lam) ≤ Ccut) (hD : 0 ≤ D) (n : ℕ) :
    ∑ ω, μ ω * ∑ j ∈ range n,
      (if logb 2 (cell μ (Q 0) ω / cell μ (Q j) ω) ≤ D ∧
          1 - lam < cell μ (pr (Xc j) (Q j)) ω / cell μ (Q j) ω
        then hInfo Q Xc μ j ω else 0) ≤
      (1 / (log 2 * logb 2 (1 / lam))) * (D + Ccut) * ∑ ω, μ ω := by
  set c := 1 / (log 2 * logb 2 (1 / lam)) with hcdef
  have hlpos : 0 < logb 2 (1 / lam) :=
    logb_pos (by norm_num) (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hl0, by linarith⟩)
  have hc0 : 0 ≤ c := one_div_nonneg.2 (mul_nonneg (log_pos (by norm_num)).le hlpos.le)
  have hCcut : 0 ≤ Ccut := by linarith
  set Mt := ∑ ω, μ ω with hMt
  have hroot' : ∀ ω, cell μ (Q 0) ω = Mt := by
    intro ω; unfold cell mass
    refine Finset.sum_congr rfl fun ω' _ => ?_
    simp [hroot ω' ω]
  -- step A: at each position, pair the two horizontal children
  have hA : ∀ j, ∑ ω, μ ω * (if logb 2 (cell μ (Q 0) ω / cell μ (Q j) ω) ≤ D ∧
        1 - lam < cell μ (pr (Xc j) (Q j)) ω / cell μ (Q j) ω then hInfo Q Xc μ j ω else 0) ≤
      c * ∑ ω, μ ω * (if logb 2 (cell μ (Q 0) ω / cell μ (Q j) ω) ≤ D ∧
        cell μ (pr (Xc j) (Q j)) ω / cell μ (Q j) ω < lam
        then min (hInfo Q Xc μ j ω) Ccut else 0) := by
    intro j
    set V := pr (Xc j) (Q j) with hV
    set cnt : β → Prop := fun q => logb 2 (Mt / mass μ (Q j) q) ≤ D with hcnt
    set FH : Bool × β → ℝ := fun v => if cnt v.2 ∧ 1 - lam < mass μ V v / mass μ (Q j) v.2
      then logb 2 (mass μ (Q j) v.2 / mass μ V v) else 0 with hFH
    set FL : Bool × β → ℝ := fun v => if cnt v.2 ∧ mass μ V v / mass μ (Q j) v.2 < lam
      then min (logb 2 (mass μ (Q j) v.2 / mass μ V v)) Ccut else 0 with hFL
    have ht : ∀ ω, V ω ∈ (univ : Finset Bool) ×ˢ (univ.image (Q j)) := fun ω =>
      Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩
    have e1 : ∑ ω, μ ω * (if logb 2 (cell μ (Q 0) ω / cell μ (Q j) ω) ≤ D ∧
        1 - lam < cell μ V ω / cell μ (Q j) ω then hInfo Q Xc μ j ω else 0) =
        ∑ ω, μ ω * FH (V ω) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hroot' ω]
      simp only [hFH, hcnt, hInfo, cell, hV, pr]
    have e2 : ∑ ω, μ ω * (if logb 2 (cell μ (Q 0) ω / cell μ (Q j) ω) ≤ D ∧
        cell μ V ω / cell μ (Q j) ω < lam then min (hInfo Q Xc μ j ω) Ccut else 0) =
        ∑ ω, μ ω * FL (V ω) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hroot' ω]
      simp only [hFL, hcnt, hInfo, cell, hV, pr]
    rw [e1, e2, sum_mul_comp V _ ht FH, sum_mul_comp V _ ht FL, Finset.sum_product_right,
      Finset.sum_product_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    simp only [Fintype.sum_bool]
    have hsplit := sum_mass_bool (μ := μ) (Xc j) (Q j) q
    set a := mass μ V (true, q) with ha
    set b := mass μ V (false, q) with hb
    have ha0 : 0 ≤ a := mass_nonneg hμ _ _
    have hb0 : 0 ≤ b := mass_nonneg hμ _ _
    have hq : mass μ (Q j) q = a + b := hsplit.symm
    simp only [hFH, hFL, hq]
    by_cases hc : cnt q
    · simp only [hc, true_and]
      have := two_child_le hl0 hl hcut ha0 hb0
      have hmul : ∀ (P : Prop) [Decidable P] (x y : ℝ), x * (if P then y else 0) =
          if P then x * y else 0 := by intro P _ x y; split_ifs <;> simp
      simp only [hmul]
      calc _ ≤ _ := this
        _ = _ := by ring
    · simp [hc]
  -- step B: along each path the truncated informations sum to at most `D + C_cut`
  have hB : ∀ ω, 0 < μ ω → ∑ j ∈ range n, (if logb 2 (cell μ (Q 0) ω / cell μ (Q j) ω) ≤ D
      then min (hInfo Q Xc μ j ω) Ccut else 0) ≤ D + Ccut := by
    intro ω hω
    refine le_trans (Finset.sum_le_sum fun j _ => ?_)
      (truncated_path_sum (fun i => max (hInfo Q Xc μ i ω) 0) (fun i => le_max_right _ _) hD
        hCcut n)
    have hnn : ∀ i, max (hInfo Q Xc μ i ω) 0 = hInfo Q Xc μ i ω :=
      fun i => max_eq_left (hInfo_nonneg Q Xc hμ i ω)
    simp only [hnn]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ((horizontal_info_le_leaf Q Xc hμ hQ hω j).trans h1) h2
    · exact le_min (hInfo_nonneg Q Xc hμ j ω) hCcut
    · exact le_rfl
  calc _ = ∑ j ∈ range n, ∑ ω, μ ω * (if logb 2 (cell μ (Q 0) ω / cell μ (Q j) ω) ≤ D ∧
          1 - lam < cell μ (pr (Xc j) (Q j)) ω / cell μ (Q j) ω then hInfo Q Xc μ j ω else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ range n, c * ∑ ω, μ ω * (if logb 2 (cell μ (Q 0) ω / cell μ (Q j) ω) ≤ D ∧
          cell μ (pr (Xc j) (Q j)) ω / cell μ (Q j) ω < lam
          then min (hInfo Q Xc μ j ω) Ccut else 0) := Finset.sum_le_sum fun j _ => hA j
    _ ≤ c * ∑ ω, μ ω * ∑ j ∈ range n, (if logb 2 (cell μ (Q 0) ω / cell μ (Q j) ω) ≤ D
          then min (hInfo Q Xc μ j ω) Ccut else 0) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hc0
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hμ ω)
        by_cases h1 : logb 2 (cell μ (Q 0) ω / cell μ (Q j) ω) ≤ D
        · by_cases h2 : cell μ (pr (Xc j) (Q j)) ω / cell μ (Q j) ω < lam
          · simp [h1, h2]
          · rw [if_neg (fun h => h2 h.2), if_pos h1]
            exact le_min (hInfo_nonneg Q Xc hμ j ω) hCcut
        · simp [h1]
    _ ≤ c * ∑ ω, μ ω * (D + Ccut) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) hc0
        rcases (hμ ω).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (hB ω h0) (hμ ω)
    _ = c * (D + Ccut) * Mt := by rw [hMt, ← Finset.sum_mul]; ring

/-- The item-2 loss is an arbitrarily small multiple of `D`: given `C` and `η > 0`, for all small
`λ` the factor `(1 + C)/(ln 2 · log₂(1/λ))` is at most `η`. -/
theorem prop6_2_px_small {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ < 1 / 2 ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      (1 + C) / (log 2 * logb 2 (1 / lam)) ≤ η := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  set T : ℝ := (1 + C) / (η * log 2) + 2 with hT
  have hT0 : 2 ≤ T := by
    have : 0 ≤ (1 + C) / (η * log 2) := div_nonneg (by linarith) (mul_pos hη hl2).le
    linarith
  refine ⟨(2:ℝ) ^ (-T), Real.rpow_pos_of_pos (by norm_num) _, ?_, ?_⟩
  · calc (2:ℝ) ^ (-T) ≤ 2 ^ (-(2:ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ < 1 / 2 := by norm_num
  · intro lam hl0 hle
    have hlog : T ≤ logb 2 (1 / lam) := by
      have h1 : (2:ℝ) ^ T ≤ 1 / lam := by
        rw [le_div_iff₀ hl0]
        calc (2:ℝ) ^ T * lam ≤ 2 ^ T * 2 ^ (-T) :=
              mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num) _)
          _ = 1 := by rw [← Real.rpow_add (by norm_num)]; simp
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos (by norm_num) T)
        h1
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have hTpos : 0 < T := by linarith
    rw [div_le_iff₀ (mul_pos hl2 (lt_of_lt_of_le hTpos hlog))]
    have h2 : (1 + C) ≤ η * (log 2 * T) := by
      have : η * (log 2 * ((1 + C) / (η * log 2))) = 1 + C := by field_simp
      have h3 : η * (log 2 * T) = η * (log 2 * ((1 + C) / (η * log 2))) + 2 * η * log 2 := by
        rw [hT]; ring
      nlinarith [mul_pos hη hl2]
    calc 1 + C ≤ η * (log 2 * T) := h2
      _ ≤ η * (log 2 * logb 2 (1 / lam)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hl2.le) hη.le

end Prop6_2Px

section Pairing

/-- **The pair stays close in the local coordinates (3.6).**  The original point `(x, y)` with slope
`s` and the point of the second flag `(x', y')` with slope `s'` lie in the same rectangle `Q_j` under the same end
angular cell `S_n`: both abscissae are in `[x_j, x_j + 2^{-j}]`, both slopes and the left end `s_n` of
`S_n` are in `[s_i, s_i + 2^{-i}]` (`i ≤ n`), and the sheared ordinates `y - s_n x` differ by at most
`A · 2^{-j} · 2^{-n}`.  Then `z = 2^{i+j}(y - s_i x)` and `w = 2^{i+j}(y - s(x - x_j) - s_i x_j)` differ
by at most `A + 3`. -/
theorem pair_close {A x x' y y' s s' si sn xj : ℝ} {i j n : ℕ} (hA : 0 ≤ A) (hin : i ≤ n)
    (hx : xj ≤ x ∧ x ≤ xj + 1 / 2 ^ j) (hx' : xj ≤ x' ∧ x' ≤ xj + 1 / 2 ^ j)
    (hs : si ≤ s ∧ s ≤ si + 1 / 2 ^ i) (hs' : si ≤ s' ∧ s' ≤ si + 1 / 2 ^ i)
    (hsn : si ≤ sn ∧ sn ≤ si + 1 / 2 ^ i)
    (hy : |(y - sn * x) - (y' - sn * x')| ≤ A * (1 / 2 ^ j) * (1 / 2 ^ n)) :
    |2 ^ i * 2 ^ j * (y - si * x) - 2 ^ i * 2 ^ j * (y' - si * x')| ≤ A + 3 ∧
    |2 ^ i * 2 ^ j * (y - s * (x - xj) - si * xj) - 2 ^ i * 2 ^ j * (y' - s' * (x' - xj) - si * xj)|
      ≤ A + 3 := by
  have hi : (0:ℝ) < 2 ^ i := by positivity
  have hj : (0:ℝ) < 2 ^ j := by positivity
  have hn : (2:ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hin
  set a : ℝ := 2 ^ i * 2 ^ j with ha
  have ha0 : 0 < a := by positivity
  -- the sheared ordinates in the scale of `S_i, X_j`
  have hz : |a * (y - si * x) - a * (y' - si * x')| ≤ A + 1 := by
    have e : a * (y - si * x) - a * (y' - si * x') =
        a * ((y - sn * x) - (y' - sn * x')) + a * ((sn - si) * (x - x')) := by ring
    rw [e]
    have t1 : |a * ((y - sn * x) - (y' - sn * x'))| ≤ A := by
      rw [abs_mul, abs_of_pos ha0]
      calc a * |(y - sn * x) - (y' - sn * x')| ≤ a * (A * (1 / 2 ^ j) * (1 / 2 ^ n)) :=
            mul_le_mul_of_nonneg_left hy ha0.le
        _ = A * (2 ^ i / 2 ^ n) := by rw [ha]; field_simp
        _ ≤ A * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 hn) hA
        _ = A := mul_one A
    have t2 : |a * ((sn - si) * (x - x'))| ≤ 1 := by
      rw [abs_mul, abs_of_pos ha0, abs_mul]
      have h1 : |sn - si| ≤ 1 / 2 ^ i := by rw [abs_le]; constructor <;> linarith
      have h2 : |x - x'| ≤ 1 / 2 ^ j := by rw [abs_le]; constructor <;> linarith
      calc a * (|sn - si| * |x - x'|) ≤ a * (1 / 2 ^ i * (1 / 2 ^ j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) ha0.le
        _ = 1 := by rw [ha]; field_simp
    calc _ ≤ |a * ((y - sn * x) - (y' - sn * x'))| + |a * ((sn - si) * (x - x'))| :=
          abs_add_le _ _
      _ ≤ A + 1 := add_le_add t1 t2
  refine ⟨by linarith, ?_⟩
  have e : a * (y - s * (x - xj) - si * xj) - a * (y' - s' * (x' - xj) - si * xj) =
      (a * (y - si * x) - a * (y' - si * x')) - a * ((s - si) * (x - xj)) +
        a * ((s' - si) * (x' - xj)) := by ring
  rw [e]
  have b1 : ∀ t u : ℝ, si ≤ t → t ≤ si + 1 / 2 ^ i → xj ≤ u → u ≤ xj + 1 / 2 ^ j →
      |a * ((t - si) * (u - xj))| ≤ 1 := by
    intro t u ht1 ht2 hu1 hu2
    rw [abs_of_nonneg (mul_nonneg ha0.le (mul_nonneg (by linarith) (by linarith)))]
    calc a * ((t - si) * (u - xj)) ≤ a * (1 / 2 ^ i * (1 / 2 ^ j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (by linarith)
            (by positivity)) ha0.le
      _ = 1 := by rw [ha]; field_simp
  have k1 := b1 s x hs.1 hs.2 hx.1 hx.2
  have k2 := b1 s' x' hs'.1 hs'.2 hx'.1 hx'.2
  calc _ ≤ |a * (y - si * x) - a * (y' - si * x') - a * ((s - si) * (x - xj))| +
        |a * ((s' - si) * (x' - xj))| := abs_add_le _ _
    _ ≤ (|a * (y - si * x) - a * (y' - si * x')| + |a * ((s - si) * (x - xj))|) +
        |a * ((s' - si) * (x' - xj))| := by
        gcongr; exact abs_sub _ _
    _ ≤ A + 3 := by linarith

/-- The point of the second flag lies in the other horizontal child of `X_j`, so in the coordinate
`b'` of (3.6) (width of `X_j` equal to `1`, line separating the children at `1/2`) it is at distance
at least `κ_x` from the original point once the original is at distance at least `κ_x` from that
line (first exclusion in the proof of Proposition 6.2). -/
theorem secondFlag_sep {b b' κ : ℝ} (h : |b - 1 / 2| ≥ κ)
    (hside : (b ≤ 1 / 2 ∧ 1 / 2 ≤ b') ∨ (1 / 2 ≤ b ∧ b' ≤ 1 / 2)) : κ ≤ |b - b'| := by
  rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonpos (by linarith)] at h
    rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)] at h
    rw [abs_of_nonneg (by linarith)]; linarith


/-- **The first exclusion of Proposition 6.2 and the separation of the pair.**  The point `x` of the original flag is at
distance at least `κ_x 2^{-j}` from the line `x_j + 2^{-j-1}` separating the two horizontal children
of `X_j`, and the point `x'` of the second flag lies in the other child.  Then their coordinates
`b' = 2^j (x - x_j)` of (3.6) differ by at least `κ_x`. -/
theorem secondFlag_sep_x {x x' xj κ : ℝ} {j : ℕ}
    (h : κ * (1 / 2 ^ j) ≤ |x - (xj + 1 / 2 ^ (j + 1))|)
    (hside : (x ≤ xj + 1 / 2 ^ (j + 1) ∧ xj + 1 / 2 ^ (j + 1) ≤ x') ∨
      (xj + 1 / 2 ^ (j + 1) ≤ x ∧ x' ≤ xj + 1 / 2 ^ (j + 1))) :
    κ ≤ |2 ^ j * (x - xj) - 2 ^ j * (x' - xj)| := by
  have hj : (0:ℝ) < 2 ^ j := by positivity
  have hm : (2:ℝ) ^ j * (1 / 2 ^ (j + 1)) = 1 / 2 := by
    rw [pow_succ]; field_simp
  have e : ∀ t : ℝ, 2 ^ j * (t - xj) - 1 / 2 = 2 ^ j * (t - (xj + 1 / 2 ^ (j + 1))) := by
    intro t; linear_combination hm
  have s1 : ∀ t, t ≤ xj + 1 / 2 ^ (j + 1) → 2 ^ j * (t - xj) ≤ 1 / 2 := fun t ht => by
    have := mul_nonpos_of_nonneg_of_nonpos hj.le (sub_nonpos.2 ht); linarith [e t]
  have s2 : ∀ t, xj + 1 / 2 ^ (j + 1) ≤ t → 1 / 2 ≤ 2 ^ j * (t - xj) := fun t ht => by
    have := mul_nonneg hj.le (sub_nonneg.2 ht); linarith [e t]
  apply secondFlag_sep
  · rw [ge_iff_le, e, abs_mul, abs_of_pos hj]
    calc κ = 2 ^ j * (κ * (1 / 2 ^ j)) := by field_simp
      _ ≤ 2 ^ j * |x - (xj + 1 / 2 ^ (j + 1))| := mul_le_mul_of_nonneg_left h hj.le
  · rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨s1 x h1, s2 x' h2⟩
    · exact Or.inr ⟨s2 x h1, s1 x' h2⟩

/-- **The two fine cells are separated.**  If the coordinates `b'` of the two points differ by at
least `κ_x` and `2^{1-r} ≤ κ_x / 2`, then any two points of their fine cells `X_{j+r}` (relative
width `2^{-r}`) are at distance at least `κ_x / 2`.  So the cells `B_1, B_2` of Lemma 3.2 are at
distance at least `κ_0 = κ_x / 2`. -/
theorem fine_cells_sep {b₁ b₂ c₁ c₂ κ : ℝ} {r : ℕ} (hb : κ ≤ |b₁ - b₂|)
    (hr : 2 / 2 ^ r ≤ κ / 2) (h₁ : |c₁ - b₁| ≤ 1 / 2 ^ r) (h₂ : |c₂ - b₂| ≤ 1 / 2 ^ r) :
    κ / 2 ≤ |c₁ - c₂| := by
  have k1 := abs_le.mp h₁
  have k2 := abs_le.mp h₂
  have e : (2:ℝ) / 2 ^ r = 1 / 2 ^ r + 1 / 2 ^ r := by ring
  rcases le_abs.mp hb with hb | hb
  · exact le_abs.mpr (Or.inl (by linarith))
  · exact le_abs.mpr (Or.inr (by linarith))

end Pairing

section Eq6_6

/-- The selection label is binary: its conditional information exceeds `x` with probability at most
`2 · 2^{-x}`. -/
theorem binary_label_tail (hμ : ∀ ω, 0 ≤ μ ω) (Lb : Ω → Bool) (Hs : Ω → β) {x : ℝ}
    (hx : 0 ≤ x) :
    ∑ ω, (if x < logb 2 (cell μ Hs ω / cell μ (pr Lb Hs) ω) then μ ω else 0) ≤
      2 * (2:ℝ) ^ (-x) * ∑ ω, μ ω := by
  have h := condInfo_tail hμ Lb Hs (univ : Finset Bool) (fun ω => Finset.mem_univ _) hx
  simpa using h

end Eq6_6

end Halving.MutualInfo
