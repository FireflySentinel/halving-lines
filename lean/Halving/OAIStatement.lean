module

public import Halving.OAI.Perturbation
public import Halving.Fekete
public import Halving.Core

/-!
# The main theorem in the form of OpenAI's comparator statement

Definitions `GeneralPosition`, `halvingCount`, `Generic`, `switchCount` are those of
github.com/openai/math, lean/ComparatorChallenges/HalvingLines.lean (copied in `Halving/OAI`).
The exponent `4/3 - ε` of `OAI.PlanarHalving.power_bounds` becomes `1 + δ` for every `δ > 0`.
-/

@[expose] public section

namespace Halving

open OAI.PlanarHalving

/-! ### Rank-`k` switches of a sweep -/

section SwitchAux

open Finset

/-- The slope at which the values of `i` and `j` coincide. -/
private noncomputable def swl {ι : Type*} (C : Sweep ι) (i j : ι) : ℝ :=
  (C.y j - C.y i) / (C.x j - C.x i)

private lemma swl_val {ι : Type*} (C : Sweep ι) {i j : ι} (hij : i ≠ j) :
    C.val j (swl C i j) = C.val i (swl C i j) := by
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hij))
  have h1 : swl C i j * (C.x j - C.x i) = C.y j - C.y i := div_mul_cancel₀ _ hd
  simp only [Sweep.val]
  linear_combination h1

/-- Equal values at `s` force `s` to be the tie slope. -/
private lemma swl_of_val_eq {ι : Type*} (C : Sweep ι) {i r : ι} (hri : r ≠ i) {s : ℝ}
    (h : C.val r s = C.val i s) : s = swl C i r := by
  have hd : C.x r - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne hri)
  unfold swl
  rw [eq_div_iff hd]
  simp only [Sweep.val] at h
  linear_combination h

private lemma sw_generic_of_ne {ι : Type*} (C : Sweep ι) {s : ℝ}
    (hs : ∀ i j, s ≠ swl C i j) : C.Generic s := by
  intro a b hab
  by_contra hne
  have hd : C.x b - C.x a ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hne))
  apply hs a b
  simp only [Sweep.val] at hab
  unfold swl
  rw [eq_div_iff hd]
  linear_combination -hab

/-- A finite set of reals is uniformly separated. -/
private lemma sw_exists_sep (F : Finset ℝ) :
    ∃ ε > 0, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ε ≤ |a - b| := by
  classical
  let D : Finset ℝ :=
    ((F ×ˢ F).filter (fun p : ℝ × ℝ => p.1 ≠ p.2)).image (fun p => |p.1 - p.2|)
  by_cases hne : D.Nonempty
  · refine ⟨D.min' hne, ?_, ?_⟩
    · obtain ⟨p, hp, hpe⟩ := mem_image.mp (D.min'_mem hne)
      rw [← hpe]
      exact abs_pos.mpr (sub_ne_zero.mpr (mem_filter.mp hp).2)
    · intro a ha b hb hab
      exact D.min'_le _ (mem_image.mpr ⟨(a, b), by simp [ha, hb, hab], rfl⟩)
  · refine ⟨1, one_pos, ?_⟩
    intro a ha b hb hab
    exact absurd ⟨_, mem_image.mpr ⟨(a, b), by simp [ha, hb, hab], rfl⟩⟩ hne

/-- An affine function of the slope keeps its sign on a window around `s0` that avoids its zero. -/
private lemma sw_sign_keep {a b s0 s ε : ℝ} (hs : |s - s0| < ε) (h0 : s0 * a - b ≠ 0)
    (hsep : b / a ≠ s0 → ε ≤ |b / a - s0|) : (0 < s * a - b ↔ 0 < s0 * a - b) := by
  by_cases ha : a = 0
  · subst ha; simp
  have hz : b / a ≠ s0 := by
    intro h; apply h0; rw [← h, div_mul_cancel₀ b ha, sub_self]
  obtain ⟨z, hbz, hsep'⟩ : ∃ z, b = z * a ∧ ε ≤ |z - s0| :=
    ⟨b / a, (div_mul_cancel₀ b ha).symm, hsep hz⟩
  subst hbz
  have key : 0 < (s - z) * (s0 - z) := by
    rcases abs_lt.mp hs with ⟨h1, h2⟩
    rcases le_or_gt 0 (z - s0) with h | h
    · rw [abs_of_nonneg h] at hsep'
      have e1 : s - z < 0 := by linarith
      have e2 : s0 - z < 0 := by linarith
      exact mul_pos_of_neg_of_neg e1 e2
    · rw [abs_of_neg h] at hsep'
      have e1 : 0 < s - z := by linarith
      have e2 : 0 < s0 - z := by linarith
      exact mul_pos e1 e2
  have hprod : 0 < (s * a - z * a) * (s0 * a - z * a) := by
    have e : (s * a - z * a) * (s0 * a - z * a) = a ^ 2 * ((s - z) * (s0 - z)) := by ring
    rw [e]
    exact mul_pos (sq_pos_of_ne_zero ha) key
  constructor
  · intro h; by_contra h'; rw [not_lt] at h'; nlinarith
  · intro h; by_contra h'; rw [not_lt] at h'; nlinarith

/-- `i, j` is a rank-`k` switch of the sweep: at the slope where their values tie, no other
point ties with them and exactly `k - 1` points lie strictly above them. -/
private def SW {ι : Type*} [Fintype ι] (C : Sweep ι) (k : ℕ) (i j : ι) : Prop :=
  i ≠ j ∧ (∀ r, r ≠ i → r ≠ j → C.val r (swl C i j) ≠ C.val i (swl C i j)) ∧
    (univ.filter fun r => C.val i (swl C i j) < C.val r (swl C i j)).card + 1 = k

/-- Near the tie slope of a rank-`k` switch `i, j`, the point `i` is marked exactly when `j`
is not above it. -/
private lemma sw_marked_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Sweep ι) {k : ℕ}
    {i j : ι} (h : SW C k i j)
    {ε : ℝ} (hsep : ∀ r, swl C i r ≠ swl C i j → ε ≤ |swl C i r - swl C i j|)
    {s : ℝ} (hs : |s - swl C i j| < ε) :
    i ∈ C.marked k s ↔ ¬ C.val i s < C.val j s := by
  obtain ⟨hij, hno, hU⟩ := h
  set m := (univ.filter fun r => C.val i (swl C i j) < C.val r (swl C i j)).card with hm
  have hj0 : ¬ C.val i (swl C i j) < C.val j (swl C i j) := by
    rw [swl_val C hij]; exact lt_irrefl _
  have keep : ∀ r, r ≠ j →
      (C.val i s < C.val r s ↔ C.val i (swl C i j) < C.val r (swl C i j)) := by
    intro r hrj
    by_cases hri : r = i
    · subst hri; simp
    have hk := sw_sign_keep (a := C.x r - C.x i) (b := C.y r - C.y i) hs ?_
      (fun hne => hsep r hne)
    · have e : ∀ u, C.val r u - C.val i u = u * (C.x r - C.x i) - (C.y r - C.y i) := by
        intro u; simp only [Sweep.val]; ring
      have e1 := e s
      have e2 := e (swl C i j)
      constructor
      · intro hh; have := hk.mp (by linarith); linarith
      · intro hh; have := hk.mpr (by linarith); linarith
    · intro h0
      apply hno r hri hrj
      simp only [Sweep.val]
      linear_combination h0
  have hcard : (univ.filter fun r => C.val i s < C.val r s).card =
      if C.val i s < C.val j s then m + 1 else m := by
    split_ifs with hj
    · have e : (univ.filter fun r => C.val i s < C.val r s) =
          insert j (univ.filter fun r => C.val i (swl C i j) < C.val r (swl C i j)) := by
        ext r
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        by_cases hrj : r = j
        · subst hrj; simp [hj]
        · rw [keep r hrj]; simp [hrj]
      rw [e, card_insert_of_notMem]
      simp [hj0]
    · have e : (univ.filter fun r => C.val i s < C.val r s) =
          (univ.filter fun r => C.val i (swl C i j) < C.val r (swl C i j)) := by
        ext r
        simp only [mem_filter, mem_univ, true_and]
        by_cases hrj : r = j
        · subst hrj; simp [hj, hj0]
        · exact keep r hrj
      rw [e]
  rw [Sweep.mem_marked, hcard]
  by_cases hj : C.val i s < C.val j s
  · simp only [hj, ↓reduceIte, not_true_eq_false, iff_false]; omega
  · simp only [hj, ↓reduceIte, not_false_eq_true, iff_true]; omega

/-- The first point of a rank-`k` switch is active on a small window around the tie slope. -/
private lemma sw_active {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Sweep ι) {k : ℕ}
    {i j : ι} (h : SW C k i j) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r, swl C i r ≠ swl C i j → 2 * δ ≤ |swl C i r - swl C i j|)
    (hgen : ∀ s, |s - swl C i j| = δ → C.Generic s) :
    C.Active k (swl C i j - δ) (swl C i j + δ) i := by
  have hlo : |swl C i j - δ - swl C i j| = δ := by
    rw [show swl C i j - δ - swl C i j = -δ by ring, abs_neg, abs_of_pos hδ]
  have hhi : |swl C i j + δ - swl C i j| = δ := by
    rw [show swl C i j + δ - swl C i j = δ by ring, abs_of_pos hδ]
  have m1 := sw_marked_iff C h hsep (s := swl C i j - δ) (by rw [hlo]; linarith)
  have m2 := sw_marked_iff C h hsep (s := swl C i j + δ) (by rw [hhi]; linarith)
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm h.1))
  have hv : ∀ s, C.val j s - C.val i s = (s - swl C i j) * (C.x j - C.x i) := by
    intro s
    have := swl_val C h.1
    simp only [Sweep.val] at this ⊢
    linear_combination this
  have g1 := hgen _ hlo
  have g2 := hgen _ hhi
  have v1 := hv (swl C i j - δ)
  have v2 := hv (swl C i j + δ)
  rw [show swl C i j - δ - swl C i j = -δ by ring] at v1
  rw [show swl C i j + δ - swl C i j = δ by ring] at v2
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have p1 := mul_neg_of_pos_of_neg hδ hneg
    refine ⟨swl C i j + δ, swl C i j - δ, by linarith, le_refl _, le_refl _, by linarith,
      g2, g1, ?_, ?_⟩
    · rw [m2]; intro hlt; linarith
    · rw [m1, not_not]; linarith
  · have p1 := mul_pos hδ hpos
    refine ⟨swl C i j - δ, swl C i j + δ, le_refl _, by linarith, by linarith, le_refl _,
      g1, g2, ?_, ?_⟩
    · rw [m1]; intro hlt; linarith
    · rw [m2, not_not]; linarith

/-! ### From a generic point set to the sweep -/

private lemma oai_slope_symm (p q : Point) : slope p q = slope q p := by
  unfold OAI.PlanarHalving.slope
  rw [← neg_sub p.2 q.2, ← neg_sub p.1 q.1, neg_div_neg_eq]

/-- For generic `P`, two pairs with the same slope are the same unordered pair. -/
private lemma oai_slope_inj {n : ℕ} {P : Fin n → Point} (hP : Generic P) {i j a b : Fin n}
    (hij : i ≠ j) (hab : a ≠ b) (hs : slope (P i) (P j) = slope (P a) (P b)) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hab with h2 | h2
  · exact Or.inl (hP.2.2.1 i j a b h1 h2 hs)
  · rw [oai_slope_symm (P a)] at hs
    obtain ⟨e1, e2⟩ := hP.2.2.1 i j b a h1 h2 hs
    exact Or.inr ⟨e1, e2⟩
  · rw [oai_slope_symm (P i)] at hs
    obtain ⟨e1, e2⟩ := hP.2.2.1 j i a b h1 h2 hs
    exact Or.inr ⟨e2, e1⟩
  · rw [oai_slope_symm (P i), oai_slope_symm (P a)] at hs
    obtain ⟨e1, e2⟩ := hP.2.2.1 j i b a h1 h2 hs
    exact Or.inl ⟨e2, e1⟩

end SwitchAux

open Finset in
/-- Generic sets: the rank-`k` switches are `switchCount P k` disjoint intervals of activity at
least one point, so `1/n ∈ AValues (switchCount P k)`. -/
theorem inv_mem_AValues_switchCount {n : ℕ} {P : Fin n → Point} (hP : Generic P) {k : ℕ}
    (hX : switchCount P k ≠ 0) : (1 : ℝ) / n ∈ AValues (switchCount P k) := by
  classical
  -- the sweep of `P`
  let C : Sweep (Fin n) := ⟨fun r => (P r).1, fun r => (P r).2, fun a b hab => by
    by_contra hne; exact hP.2.1 a b hne hab⟩
  have hsl : ∀ i j, swl C i j = slope (P i) (P j) := fun _ _ => rfl
  have hbelow : ∀ i j, belowCount P i j =
      (univ.filter fun r => C.val i (swl C i j) < C.val r (swl C i j)).card := by
    intro i j
    unfold belowCount
    dsimp only
    rw [← hsl]
    apply congrArg Finset.card
    apply filter_congr
    intro r _
    simp only [C, Sweep.val]
    constructor <;> intro hh <;> linarith
  -- the rank-`k` switching pairs
  let E : Finset (Fin n × Fin n) := univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ 0 < k ∧ k < n ∧ belowCount P ij.1 ij.2 = k - 1
  have hEcard : E.card = switchCount P k := rfl
  have hSW : ∀ ij ∈ E, SW C k ij.1 ij.2 := by
    rintro ⟨i, j⟩ hij
    obtain ⟨hlt, hk0, -, hb⟩ : i < j ∧ 0 < k ∧ k < n ∧ belowCount P i j = k - 1 :=
      (mem_filter.mp hij).2
    have hbe := hbelow i j
    refine ⟨hlt.ne, ?_, ?_⟩
    · intro r hri hrj heq
      have h1 := swl_of_val_eq C hri heq
      rw [hsl, hsl] at h1
      rcases oai_slope_inj hP hlt.ne (Ne.symm hri) h1 with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact hrj h2.symm
      · exact hri h2.symm
    · show (univ.filter fun r => C.val i (swl C i j) < C.val r (swl C i j)).card + 1 = k
      omega
  -- critical slopes and their separation
  let F : Finset ℝ := (univ : Finset (Fin n × Fin n)).image fun ij => swl C ij.1 ij.2
  have hslF : ∀ a b, swl C a b ∈ F := fun a b => mem_image.mpr ⟨(a, b), mem_univ _, rfl⟩
  obtain ⟨ε, hε, hF⟩ := sw_exists_sep F
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hgen : ∀ s0 ∈ F, ∀ s, |s - s0| = δ → C.Generic s := by
    intro s0 hs0 s hs
    apply sw_generic_of_ne
    intro a b hab
    have hne : swl C a b ≠ s0 := by
      intro e; rw [hab, e, sub_self, abs_zero] at hs; linarith
    have := hF _ (hslF a b) _ hs0 hne
    rw [← hab, hs] at this
    linarith
  -- switching slopes
  let H : Finset ℝ := E.image fun ij => swl C ij.1 ij.2
  have hHF : ∀ s ∈ H, ∃ ij ∈ E, swl C ij.1 ij.2 = s := fun s hs => mem_image.mp hs
  have hHsubF : ∀ s ∈ H, s ∈ F := by
    intro s hs; obtain ⟨ij, -, rfl⟩ := hHF s hs; exact hslF _ _
  have hHcard : H.card = switchCount P k := by
    rw [← hEcard]
    apply card_image_of_injOn
    rintro ⟨i, j⟩ hij ⟨a, b⟩ hab hs
    have h1 := (mem_filter.mp hij).2.1
    have h2 := (mem_filter.mp hab).2.1
    simp only [hsl] at hs
    obtain ⟨e1, e2⟩ := hP.2.2.1 i j a b h1 h2 hs
    rw [e1, e2]
  have hle : switchCount P k ≤ H.card := hHcard.ge
  -- the intervals
  let σ : Fin (switchCount P k) → ℝ := fun a => H.orderEmbOfFin rfl (Fin.castLE hle a)
  have hσH : ∀ a, σ a ∈ H := fun a => H.orderEmbOfFin_mem rfl _
  have hσmono : StrictMono σ := fun a b hab =>
    (H.orderEmbOfFin rfl).strictMono (by exact hab)
  have habs : ∀ a, |σ a - δ - σ a| = δ ∧ |σ a + δ - σ a| = δ := by
    intro a
    refine ⟨?_, ?_⟩
    · rw [show σ a - δ - σ a = -δ by ring, abs_neg, abs_of_pos hδ]
    · rw [show σ a + δ - σ a = δ by ring, abs_of_pos hδ]
  let I : Intervals C (switchCount P k) :=
    { u := fun a => σ a - δ
      v := fun a => σ a + δ
      gen_u := fun a => hgen _ (hHsubF _ (hσH a)) _ (habs a).1
      gen_v := fun a => hgen _ (hHsubF _ (hσH a)) _ (habs a).2
      lt := fun a => by linarith
      disj := fun a b hab => by
        have h1 := hσmono hab
        have h2 := hF _ (hHsubF _ (hσH a)) _ (hHsubF _ (hσH b)) (ne_of_lt h1)
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h1)] at h2
        linarith }
  -- `n > 0`
  have hNpos : 0 < n := by
    obtain ⟨ij, hij⟩ := card_pos.mp (Nat.pos_of_ne_zero (hEcard ▸ hX))
    exact Fin.pos ij.1
  rw [AValues, Set.mem_ofPred_eq]
  refine ⟨by positivity, n, C, k, I, hNpos, ?_⟩
  intro a
  obtain ⟨⟨i, j⟩, hijE, hs⟩ := hHF _ (hσH a)
  have hv := hSW _ hijE
  have hact : C.Active k (I.u a) (I.v a) i := by
    show C.Active k (σ a - δ) (σ a + δ) i
    rw [← hs]
    exact sw_active C hv hδ
      (fun r hr => by have := hF _ (hslF i r) _ (hslF i j) hr; linarith)
      (fun s hs' => hgen _ (hslF i j) s hs')
  have hpos : 1 ≤ C.activity k (I.u a) (I.v a) :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hact⟩⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  rw [one_div_mul_cancel hn]
  exact_mod_cast hpos

/-- **All ranks.**  For every `δ > 0`: `switchCount P k ≤ C n^{1+δ}` for generic `P` and all `k`. -/
theorem switch_near_linear (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ P : Fin n → Point, Generic P →
      ∀ k : ℕ, k ≤ n → (switchCount P k : ℝ) ≤ C * (n : ℝ) ^ (1 + δ) := by
  -- the exponent `1 - ε = 1 / (1 + δ)`
  set ε : ℝ := δ / (1 + δ) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨C, hC, hCb⟩ := A_bound_of_core core ε hε0
  have haγ : (1 - ε) * (1 + δ) = 1 := by
    rw [hε]; field_simp; ring
  refine ⟨C ^ (1 + δ), fun n hn P hP k _ => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hX : switchCount P k = 0
  · rw [hX, Nat.cast_zero]
    exact mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hn0.le _)
  · have hX1 : 1 ≤ switchCount P k := Nat.one_le_iff_ne_zero.2 hX
    have hle : (1 : ℝ) / n ≤ A (switchCount P k) :=
      le_csSup (AValues_bddAbove hX1) (inv_mem_AValues_switchCount hP hX)
    have hb := hCb _ hX1
    have hX0 : (0 : ℝ) < (switchCount P k : ℝ) := by exact_mod_cast hX1
    set Q : ℝ := (switchCount P k : ℝ) ^ (1 - ε) with hQ
    have hQ0 : 0 < Q := Real.rpow_pos_of_pos hX0 _
    have hneg : (switchCount P k : ℝ) ^ (-(1 - ε)) = Q⁻¹ := by
      rw [hQ, Real.rpow_neg hX0.le]
    rw [hneg] at hb
    have h1 : (1 : ℝ) / n ≤ C * Q⁻¹ := hle.trans hb
    have h2 : Q ≤ C * n := by
      have h3 : Q * (1 / (n : ℝ)) ≤ Q * (C * Q⁻¹) :=
        mul_le_mul_of_nonneg_left h1 hQ0.le
      have h4 : Q * (C * Q⁻¹) = C := by field_simp
      rw [h4] at h3
      have h5 : Q / (n : ℝ) ≤ C := by simpa [div_eq_mul_inv] using h3
      rw [div_le_iff₀ hn0] at h5
      linarith
    calc (switchCount P k : ℝ) = Q ^ (1 + δ) := by
          rw [hQ, ← Real.rpow_mul hX0.le, haγ, Real.rpow_one]
      _ ≤ (C * n) ^ (1 + δ) := Real.rpow_le_rpow hQ0.le h2 (by positivity)
      _ = C ^ (1 + δ) * (n : ℝ) ^ (1 + δ) := Real.mul_rpow hC.le hn0.le

/-- **Halving lines.**  For every `δ > 0`: `halvingCount P ≤ C n^{1+δ}` for `n` points in general
position, `n` even. -/
theorem halving_near_linear (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, Even n → n₀ ≤ n → ∀ P : Fin n → Point,
      GeneralPosition P → (halvingCount P : ℝ) ≤ C * (n : ℝ) ^ (1 + δ) := by
  obtain ⟨C, hC⟩ := switch_near_linear δ hδ
  refine ⟨C, 1, fun n hn hn1 P hP => ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := Perturbation.generic_same_halvingCount hP
  obtain ⟨m, hm⟩ := hn
  have hm' : n = 2 * m := by omega
  subst hm'
  have hm0 : 0 < m := by omega
  rw [hPQ, halvingCount_eq_middle_switchCount hm0 Q hQ]
  exact hC (2 * m) hn1 Q hQ m (by omega)

end Halving
