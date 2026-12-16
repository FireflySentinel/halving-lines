module

public import Halving.Likelihood.Count

/-!
# Proposition 6.2: the end-of-segment information bound (counterpart of (6.7))

Fix the end angle cell `S_n`, the old vertical cell and the selection outcome (the joint label
`e`), and a horizontal subcell `V` of `Q_j`.

* `W_sub_bound`, `W_range`, `card_grid_cells_le`, `card_W_cells_le_CA`: since
  `W_j - s_n x_j` and `y - s_n x` differ by at most `2^{-n-j}`, the values of `W_j` on `V` lie in
  an interval of length `(A + 1) 2^{-n-j}`, which meets at most `C_A = A + 3` cells of width
  `2^{c-n-j}`.
* `mass_small_classes`: inside `V`, the samples whose `W_j`-cell has conditional probability
  below `2^{-ε₁ K}` have mass at most `C_A 2^{-ε₁ K}` times the mass of `V`.
* `path_trunc_sum`: along a path, the truncated horizontal informations `u_j ≤ C D` of the nodes
  with `σ_e(Q_j) > 2^{-D}` add up to at most `(C + 1) D`; with `discard_weight_le` the discarded
  weight is at most `C_A 2^{-ε₁ K}` times the total, i.e. `o_K(1) W_*` (`exp_tail_small`).
* `prop6_2_end`: `{e} ∩ V ∩ W ⊆ F_n(j)` and
  `σ(F_n(j)) ≥ σ(e) σ_e(V) σ_e(W | V) ≥ 2^{-(a_l + ε₁ K)} 2^{-C D} 2^{-ε₁ K}`, i.e.
  `f_n(j) ≤ a_l + 2 ε₁ K + C D`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Halving.Likelihood

open Finset

section Geometry

/-- `W_j - s_n x_j - (y - s_n x) = -(s - s_n)(x - x_j)`. -/
theorem W_sub_bound {x y s sn xj δs δx : ℝ} (hs : 0 ≤ s - sn) (hs' : s - sn ≤ δs)
    (hx : 0 ≤ x - xj) (hx' : x - xj ≤ δx) :
    |(y - s * (x - xj)) - sn * xj - (y - sn * x)| ≤ δs * δx := by
  have e : (y - s * (x - xj)) - sn * xj - (y - sn * x) = -((s - sn) * (x - xj)) := by ring
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg hs hx)]
  exact mul_le_mul hs' hx' hx (le_trans hs hs')

/-- The range of `W_j = y - s (x - x_j)` when `y - s_n x ∈ [y₀, y₀ + h]`. -/
theorem W_range {x y s sn xj δs δx y₀ h : ℝ} (hs : 0 ≤ s - sn) (hs' : s - sn ≤ δs)
    (hx : 0 ≤ x - xj) (hx' : x - xj ≤ δx) (hy : y₀ ≤ y - sn * x) (hy' : y - sn * x ≤ y₀ + h) :
    (y₀ - δs * δx + sn * xj) ≤ y - s * (x - xj) ∧
      y - s * (x - xj) ≤ (y₀ - δs * δx + sn * xj) + (h + δs * δx) := by
  have hb := W_sub_bound (y := y) hs hs' hx hx'
  have hb' := abs_le.mp hb
  have hnn : 0 ≤ (s - sn) * (x - xj) := mul_nonneg hs hx
  have e : (y - s * (x - xj)) - sn * xj - (y - sn * x) = -((s - sn) * (x - xj)) := by ring
  constructor <;> nlinarith [hb'.1, hb'.2]

/-- Values in an interval of length `ℓ` meet at most `ℓ / w + 2` cells of a grid of mesh `w`
(cell index `⌊(v - t) / w⌋`). -/
theorem card_grid_cells_le {ι : Type*} [DecidableEq ι] (T : Finset ι) (W : ι → ℝ)
    (lo ℓ t w : ℝ) (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hW : ∀ a ∈ T, lo ≤ W a ∧ W a ≤ lo + ℓ) :
    ((T.image (fun a => ⌊(W a - t) / w⌋)).card : ℝ) ≤ ℓ / w + 2 := by
  set A := ⌊(lo - t) / w⌋
  set Bf := ⌊(lo + ℓ - t) / w⌋
  have hsub : T.image (fun a => ⌊(W a - t) / w⌋) ⊆ Finset.Icc A Bf := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    rw [Finset.mem_Icc]
    constructor
    · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith [(hW a ha).1]) hw.le)
    · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith [(hW a ha).2]) hw.le)
  have hAB : A ≤ Bf := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hw.le)
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have hnn : 0 ≤ Bf + 1 - A := by omega
  have hcast : (((Bf + 1 - A).toNat : ℕ) : ℝ) = ((Bf + 1 - A : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  have h1 : ((Bf : ℤ) : ℝ) ≤ (lo + ℓ - t) / w := Int.floor_le _
  have h2 : (lo - t) / w - 1 < ((A : ℤ) : ℝ) := Int.sub_one_lt_floor _
  have h3 : (lo + ℓ - t) / w - (lo - t) / w = ℓ / w := by field_simp; ring
  calc ((T.image (fun a => ⌊(W a - t) / w⌋)).card : ℝ)
      ≤ (((Bf + 1 - A).toNat : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((Bf + 1 - A : ℤ) : ℝ) := hcast
    _ ≤ ℓ / w + 2 := by push_cast; linarith

/-- The instance of Proposition 6.2: `h = A 2^{-n-j}`, `δs = 2^{-n}`, `δx = 2^{-j}` and cells of width
`2^{c-n-j}`; the number of cells is at most `C_A = A + 3`. -/
theorem CA_bound (A c n j : ℝ) (hA : 0 ≤ A) (hc : 0 ≤ c) :
    (A * (2:ℝ) ^ (-(n + j)) + (2:ℝ) ^ (-n) * (2:ℝ) ^ (-j)) / (2:ℝ) ^ (c - n - j) + 2 ≤ A + 3 := by
  have e : (2:ℝ) ^ (-n) * (2:ℝ) ^ (-j) = (2:ℝ) ^ (-(n + j)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [e, show A * (2:ℝ) ^ (-(n + j)) + (2:ℝ) ^ (-(n + j)) = (A + 1) * (2:ℝ) ^ (-(n + j)) by ring,
    grid_ratio_eq]
  exact grid_count_num A c hA hc

end Geometry

section Mass

variable {Ω : Type*} [Fintype Ω]

/-- Inside `Sub`, the samples whose `ℓ`-class has mass below `t` have mass at most `|T| t`, when
`ℓ` takes its values (on the support of `Sub`) in `T`. -/
theorem mass_small_classes {β : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (Sub : Ω → Prop)
    (ℓ : Ω → β) (T : Finset β) (hT : ∀ ω, Sub ω → μ ω ≠ 0 → ℓ ω ∈ T) {t : ℝ} (ht : 0 ≤ t) :
    mass μ (fun ω => Sub ω ∧ mass μ (fun x => Sub x ∧ ℓ x = ℓ ω) < t) ≤ T.card * t := by
  classical
  let c : β → ℝ := fun b => if mass μ (fun x => Sub x ∧ ℓ x = b) < t then 1 else 0
  have hc_nn : ∀ b, 0 ≤ c b := fun b => by simp only [c]; split_ifs <;> norm_num
  have hpt : ∀ ω, μ ω * ind (fun ω => Sub ω ∧ mass μ (fun x => Sub x ∧ ℓ x = ℓ ω) < t) ω ≤
      μ ω * ∑ b ∈ T, c b * ind (fun x => Sub x ∧ ℓ x = b) ω := by
    intro ω
    by_cases h0 : μ ω = 0
    · rw [h0, zero_mul, zero_mul]
    by_cases hE : Sub ω ∧ mass μ (fun x => Sub x ∧ ℓ x = ℓ ω) < t
    · rw [ind_pos (E := fun ω => Sub ω ∧ mass μ (fun x => Sub x ∧ ℓ x = ℓ ω) < t) hE]
      apply mul_le_mul_of_nonneg_left _ (hμ ω)
      have hmem : ℓ ω ∈ T := hT ω hE.1 h0
      have hterm : c (ℓ ω) * ind (fun x => Sub x ∧ ℓ x = ℓ ω) ω = 1 := by
        have hc1 : c (ℓ ω) = 1 := by simp [c, hE.2]
        rw [hc1, one_mul]
        exact ind_pos (E := fun x => Sub x ∧ ℓ x = ℓ ω) ⟨hE.1, rfl⟩
      rw [← hterm]
      exact Finset.single_le_sum (f := fun b => c b * ind (fun x => Sub x ∧ ℓ x = b) ω)
        (fun b _ => mul_nonneg (hc_nn b) (ind_nonneg _ _)) hmem
    · rw [ind_neg (E := fun ω => Sub ω ∧ mass μ (fun x => Sub x ∧ ℓ x = ℓ ω) < t) hE, mul_zero]
      exact mul_nonneg (hμ ω)
        (Finset.sum_nonneg fun b _ => mul_nonneg (hc_nn b) (ind_nonneg _ _))
  calc mass μ (fun ω => Sub ω ∧ mass μ (fun x => Sub x ∧ ℓ x = ℓ ω) < t)
      ≤ ex μ (fun ω => ∑ b ∈ T, c b * ind (fun x => Sub x ∧ ℓ x = b) ω) :=
        Finset.sum_le_sum fun ω _ => hpt ω
    _ = ∑ b ∈ T, c b * mass μ (fun x => Sub x ∧ ℓ x = b) := by
        rw [ex_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [ex_const_mul]; rfl
    _ ≤ ∑ _b ∈ T, t := by
        apply Finset.sum_le_sum
        intro b _
        simp only [c]
        split_ifs with h
        · rw [one_mul]; exact h.le
        · rw [zero_mul]; exact ht
    _ = T.card * t := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Off the small-class exception, the sample's own `W`-cell has conditional probability at
least `2^{-ε₁ K}` inside `e ∩ V` (the hypothesis `hW` of `prop6_2_end`). -/
theorem condW_of_not_small {β : Type*} {μ : Ω → ℝ} (Sub : Ω → Prop) (ℓ : Ω → β) {ω : Ω}
    {r : ℝ} (hne : ¬ mass μ (fun x => Sub x ∧ ℓ x = ℓ ω) < r * mass μ Sub) :
    r * mass μ Sub ≤ mass μ (fun x => Sub x ∧ ℓ x = ℓ ω) :=
  not_lt.mp hne

end Mass

section Weight

/-- Along a path the truncated informations of the nodes with mass above `2^{-D}` add up to at
most `(C + 1) D`.  Nodes `0, …, J` have masses `m j` with `m 0 ≤ 1` and `m J > 2^{-D}`; the
information of each node before the last is at most the drop `log m_j - log m_{j+1}`, and the
last one is truncated at `C D`. -/
theorem path_trunc_sum (m u : ℕ → ℝ) (J : ℕ) {C D : ℝ} (hm0 : m 0 ≤ 1)
    (hmpos : ∀ j ≤ J, 0 < m j) (hmJ : (2:ℝ) ^ (-D) < m J)
    (hstep : ∀ j < J, u j ≤ Real.logb 2 (m j) - Real.logb 2 (m (j+1)))
    (hlast : u J ≤ C * D) :
    ∑ j ∈ range (J+1), u j ≤ (C + 1) * D := by
  rw [Finset.sum_range_succ]
  have htel : ∑ j ∈ range J, u j ≤ Real.logb 2 (m 0) - Real.logb 2 (m J) := by
    calc ∑ j ∈ range J, u j
        ≤ ∑ j ∈ range J, (Real.logb 2 (m j) - Real.logb 2 (m (j+1))) :=
          Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.mp hj)
      _ = Real.logb 2 (m 0) - Real.logb 2 (m J) :=
          Finset.sum_range_sub' (fun j => Real.logb 2 (m j)) J
  have h0 : Real.logb 2 (m 0) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (hmpos 0 (Nat.zero_le J)).le hm0
  have hJ : -D < Real.logb 2 (m J) := by
    have := Real.logb_lt_logb (b := 2) (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hmJ
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  linarith

/-- The horizontal information of a step is at most the full information when the child is
contained in the horizontal child: `0 < m_{child} ≤ m_X ≤ m_{parent}` gives
`-log (m_X / m_{parent}) ≤ log m_{parent} - log m_{child}`. -/
theorem info_le_of_sub {mc mX mp : ℝ} (hc : 0 < mc) (hcX : mc ≤ mX) (hXp : 0 < mp) :
    -Real.logb 2 (mX / mp) ≤ Real.logb 2 mp - Real.logb 2 mc := by
  have hX : 0 < mX := lt_of_lt_of_le hc hcX
  rw [Real.logb_div hX.ne' hXp.ne']
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hc hcX
  linarith

/-- The discarded weight: if at every node the discarded part has mass at most `ρ` times the
node's subcell, the weighted discarded mass is at most `ρ` times the total weight. -/
theorem discard_weight_le {ν : Type*} (I : Finset ν) (u mSmall mSub : ν → ℝ)
    (hu : ∀ x ∈ I, 0 ≤ u x) {ρ : ℝ} (hsmall : ∀ x ∈ I, mSmall x ≤ ρ * mSub x) :
    ∑ x ∈ I, u x * mSmall x ≤ ρ * ∑ x ∈ I, u x * mSub x := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  calc u x * mSmall x ≤ u x * (ρ * mSub x) := mul_le_mul_of_nonneg_left (hsmall x hx) (hu x hx)
    _ = ρ * (u x * mSub x) := by ring

end Weight

section Prop6_2End

variable {Ω : Type*} [Fintype Ω]

/-- The end-of-segment bound `f_n(j) ≤ a_l + 2ε₁K + CD` (proof of Proposition 6.2, counterpart
of (6.7)).  Events: `e` the joint label (end angle cell, old vertical cell, selection), `V` the
chosen horizontal subcell of `Q_j`, `Leaf` the chosen ordinary leaf (`Leaf ⊆ V` on `e`), `W` the
vertical cell of `F_n(j)` (§3.3) at `i = n`, `F = F_n(j)` with `{e} ∩ V ∩ W ⊆ F`.  Hypotheses from other
sections:

* `he` — the third exclusion in the proof of Proposition 6.2 (cf. (6.6)): `b_e = -log σ(e) ≤ a_l + ε₁ K`;
* `hL` — ordinary leaf (§6.1): `σ_e(Leaf) ≥ 2^{-C D}` (its information `M ≤ C D`);
* `hW` — non-exception of Proposition 6.2: `σ_e(W | V) ≥ 2^{-ε₁ K}` (see `condW_of_not_small`). -/
theorem prop6_2_end {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (e V W F Leaf : Ω → Prop)
    (hsub : ∀ ω, e ω → V ω → W ω → F ω) (hleaf : ∀ ω, e ω → Leaf ω → V ω)
    {a ε₁ K C D : ℝ}
    (he : (2:ℝ) ^ (-(a + ε₁ * K)) ≤ mass μ e)
    (hL : (2:ℝ) ^ (-(C * D)) * mass μ e ≤ mass μ (fun ω => e ω ∧ Leaf ω))
    (hW : (2:ℝ) ^ (-(ε₁ * K)) * mass μ (fun ω => e ω ∧ V ω) ≤
      mass μ (fun ω => (e ω ∧ V ω) ∧ W ω)) :
    -Real.logb 2 (mass μ F) ≤ a + 2 * ε₁ * K + C * D := by
  have p1 : (0:ℝ) < (2:ℝ) ^ (-(ε₁ * K)) := Real.rpow_pos_of_pos (by norm_num) _
  have p2 : (0:ℝ) < (2:ℝ) ^ (-(C * D)) := Real.rpow_pos_of_pos (by norm_num) _
  have hF : mass μ (fun ω => (e ω ∧ V ω) ∧ W ω) ≤ mass μ F :=
    mass_mono hμ fun ω h => hsub ω h.1.1 h.1.2 h.2
  have hV : mass μ (fun ω => e ω ∧ Leaf ω) ≤ mass μ (fun ω => e ω ∧ V ω) :=
    mass_mono hμ fun ω h => ⟨h.1, hleaf ω h.1 h.2⟩
  have hprod : (2:ℝ) ^ (-(ε₁ * K)) * ((2:ℝ) ^ (-(C * D)) * (2:ℝ) ^ (-(a + ε₁ * K)))
      ≤ mass μ F := by
    calc (2:ℝ) ^ (-(ε₁ * K)) * ((2:ℝ) ^ (-(C * D)) * (2:ℝ) ^ (-(a + ε₁ * K)))
        ≤ (2:ℝ) ^ (-(ε₁ * K)) * ((2:ℝ) ^ (-(C * D)) * mass μ e) := by gcongr
      _ ≤ (2:ℝ) ^ (-(ε₁ * K)) * mass μ (fun ω => e ω ∧ Leaf ω) := by gcongr
      _ ≤ (2:ℝ) ^ (-(ε₁ * K)) * mass μ (fun ω => e ω ∧ V ω) := by gcongr
      _ ≤ mass μ (fun ω => (e ω ∧ V ω) ∧ W ω) := hW
      _ ≤ mass μ F := hF
  have hexp : (2:ℝ) ^ (-(ε₁ * K)) * ((2:ℝ) ^ (-(C * D)) * (2:ℝ) ^ (-(a + ε₁ * K))) =
      (2:ℝ) ^ (-(a + 2 * ε₁ * K + C * D)) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [hexp] at hprod
  have hpos : (0:ℝ) < (2:ℝ) ^ (-(a + 2 * ε₁ * K + C * D)) := Real.rpow_pos_of_pos (by norm_num) _
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hprod
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
  linarith

end Prop6_2End

end Halving.Likelihood
