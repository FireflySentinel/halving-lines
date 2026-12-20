module

public import Halving.Process.Tail
public import Halving.Process.Draw

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal
namespace Halving.Process

def shiftEquiv1 (J : ℕ) (a : Fin (2 ^ J)) : ℝ ≃ᵐ ℝ where
  toFun x := ((a : ℕ) + x) / (2 : ℝ) ^ J
  invFun y := (2 : ℝ) ^ J * y - (a : ℕ)
  left_inv x := by
    have h2 : (2 : ℝ) ^ J ≠ 0 := by positivity
    field_simp [h2]
    ring
  right_inv y := by
    have h2 : (2 : ℝ) ^ J ≠ 0 := by positivity
    field_simp [h2]
    ring
  measurable_toFun := (measurable_const.add measurable_id).div_const _
  measurable_invFun := (measurable_const.mul measurable_id).sub measurable_const

def shiftEquiv (n J : ℕ) (a : Fin n → Choices.Shift J) : Tail n ≃ᵐ Tail n :=
  MeasurableEquiv.piCongrRight fun l =>
    MeasurableEquiv.piCongrRight fun c =>
      shiftEquiv1 J (if c = 0 then (a l).1 else (a l).2)

theorem tailLaw_ae_Ico (n : ℕ) :
    ∀ᵐ t ∂tailLaw n, ∀ (l : Fin n) (c : Fin 2), t l c ∈ Set.Ico (0 : ℝ) 1 := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ico]⟩
  have : IsProbabilityMeasure (tailLaw n) := ⟨tailLaw_univ n⟩
  let S : Set (Tail n) :=
    Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1
  have hSm : MeasurableSet S :=
    MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hS1 : tailLaw n S = 1 := by
    change (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin 2 => μ₁) S = 1
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun _ _ => ?_
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun _ _ => ?_
    simp [μ₁, Real.volume_Ico]
  have hcompl : tailLaw n Sᶜ = 0 := by
    rw [measure_compl hSm (measure_ne_top _ _), tailLaw_univ, hS1, tsub_self]
  rw [ae_iff]
  convert hcompl using 2
  ext t
  simp [S]

private theorem measure_pi_eq_avg_map
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {κ : Type*} [Fintype κ]
    (μ : (i : ι) → Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (c : ι → ℝ≥0∞)
    (e : (i : ι) → κ → α i ≃ᵐ α i)
    (hμ : ∀ i, μ i = c i • ∑ k : κ, Measure.map (e i k) (μ i)) :
    Measure.pi μ =
      (∏ i, c i) • ∑ f : ι → κ,
        Measure.map (MeasurableEquiv.piCongrRight fun i => e i (f i)) (Measure.pi μ) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  have hterm : ∀ f : ι → κ,
      Measure.map (MeasurableEquiv.piCongrRight fun i => e i (f i)) (Measure.pi μ) (Set.univ.pi s) =
        ∏ i, Measure.map (e i (f i)) (μ i) (s i) := by
    intro f
    rw [MeasurableEquiv.map_apply]
    have hpre : (MeasurableEquiv.piCongrRight fun i => e i (f i)) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => (e i (f i)) ⁻¹' (s i) := by
      ext x
      exact Iff.rfl
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [MeasurableEquiv.map_apply]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : ι) (k : κ) => Measure.map (e i k) (μ i) (s i)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [hμ i]
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]

theorem unitLaw_eq_avg_map (J : ℕ) :
    (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) =
      ((2 : ℝ≥0∞) ^ J)⁻¹ • ∑ a : Fin (2 ^ J),
        Measure.map (shiftEquiv1 J a) ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
  set μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  have h2ne : (2 : ℝ) ^ J ≠ 0 := h2pos.ne'
  let I : Fin (2 ^ J) → Set ℝ := fun a =>
    Set.Ico (((a : ℕ) : ℝ) / (2 : ℝ) ^ J) ((((a : ℕ) : ℝ) + 1) / (2 : ℝ) ^ J)
  have hpre : ∀ (s : Set ℝ) (a : Fin (2 ^ J)),
      shiftEquiv1 J a ⁻¹' s ∩ Set.Ico (0 : ℝ) 1 = shiftEquiv1 J a ⁻¹' (s ∩ I a) := by
    intro s a
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, shiftEquiv1, I,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hxs, hx0, hx1⟩
      refine ⟨hxs, ?_, ?_⟩
      · exact div_le_div_of_nonneg_right (by linarith) h2pos.le
      · exact div_lt_div_of_pos_right (by linarith) h2pos
    · rintro ⟨hxs, hlo, hhi⟩
      refine ⟨hxs, ?_, ?_⟩
      · have := (div_le_div_iff_of_pos_right h2pos).mp hlo
        linarith
      · have := (div_lt_div_iff_of_pos_right h2pos).mp hhi
        linarith
  have hvol_pre : ∀ (a : Fin (2 ^ J)) (t : Set ℝ),
      volume (shiftEquiv1 J a ⁻¹' t) = (2 : ℝ≥0∞) ^ J * volume t := by
    intro a t
    have hcomp : shiftEquiv1 J a ⁻¹' t =
        (fun x : ℝ => ((a : ℕ) : ℝ) + x) ⁻¹' ((fun y : ℝ => ((2 : ℝ) ^ J)⁻¹ * y) ⁻¹' t) := by
      ext x
      simp [shiftEquiv1, div_eq_inv_mul]
    rw [hcomp, measure_preimage_add, Real.volume_preimage_mul_left (inv_ne_zero h2ne)]
    congr 1
    rw [inv_inv, abs_of_pos h2pos, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 ^ J))) I := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · have hle : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hlt
      have h1 : (((a : ℕ) : ℝ) + 1) / (2 : ℝ) ^ J ≤ ((b : ℕ) : ℝ) / (2 : ℝ) ^ J :=
        div_le_div_of_nonneg_right hle h2pos.le
      linarith [hxa.2, hxb.1]
    · have hle : ((b : ℕ) : ℝ) + 1 ≤ ((a : ℕ) : ℝ) := by exact_mod_cast hgt
      have h1 : (((b : ℕ) : ℝ) + 1) / (2 : ℝ) ^ J ≤ ((a : ℕ) : ℝ) / (2 : ℝ) ^ J :=
        div_le_div_of_nonneg_right hle h2pos.le
      linarith [hxb.2, hxa.1]
  have hunion : (⋃ a ∈ (Finset.univ : Finset (Fin (2 ^ J))), I a) = Set.Ico (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_Ico, I]
    constructor
    · rintro ⟨a, hlo, hhi⟩
      have h0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) / (2 : ℝ) ^ J := by positivity
      have h1 : (((a : ℕ) : ℝ) + 1) / (2 : ℝ) ^ J ≤ 1 := by
        rw [div_le_one h2pos]
        have ha : (a : ℕ) + 1 ≤ 2 ^ J := a.isLt
        exact_mod_cast ha
      exact ⟨h0.trans hlo, hhi.trans_le h1⟩
    · rintro ⟨hx0, hx1⟩
      have hxmul0 : 0 ≤ x * (2 : ℝ) ^ J := mul_nonneg hx0 h2pos.le
      have hxmul1 : x * (2 : ℝ) ^ J < (2 : ℝ) ^ J := by nlinarith
      have hklt : ⌊x * (2 : ℝ) ^ J⌋₊ < 2 ^ J := by
        rw [Nat.floor_lt hxmul0]
        exact_mod_cast hxmul1
      refine ⟨⟨⌊x * (2 : ℝ) ^ J⌋₊, hklt⟩, ?_, ?_⟩
      · rw [div_le_iff₀ h2pos]
        exact Nat.floor_le hxmul0
      · rw [lt_div_iff₀ h2pos]
        exact Nat.lt_floor_add_one _
  refine Measure.ext fun s hs => ?_
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  have hterm : ∀ a : Fin (2 ^ J),
      Measure.map (shiftEquiv1 J a) μ₁ s = (2 : ℝ≥0∞) ^ J * volume (s ∩ I a) := by
    intro a
    rw [MeasurableEquiv.map_apply, Measure.restrict_apply ((shiftEquiv1 J a).measurable hs),
      hpre, hvol_pre]
  simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc]
  have h2e0 : (2 : ℝ≥0∞) ^ J ≠ 0 := by positivity
  have h2etop : (2 : ℝ≥0∞) ^ J ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [ENNReal.inv_mul_cancel h2e0 h2etop, one_mul]
  have hdisj_s : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 ^ J))) (fun a => s ∩ I a) :=
    hdisj.mono fun a => Set.inter_subset_right
  rw [← measure_biUnion_finset hdisj_s (fun a _ => hs.inter measurableSet_Ico)]
  have hunion_s : (⋃ a ∈ (Finset.univ : Finset (Fin (2 ^ J))), (s ∩ I a)) = s ∩ Set.Ico (0 : ℝ) 1 := by
    rw [← Set.inter_iUnion₂, hunion]
  rw [hunion_s, Measure.restrict_apply hs]

theorem tailLaw_eq_avg_map (n J : ℕ) :
    tailLaw n =
      (((((2 : ℝ≥0∞) ^ J) ^ 2)⁻¹) ^ n) • ∑ a : Fin n → Choices.Shift J,
        Measure.map (shiftEquiv n J a) (tailLaw n) := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ico]⟩
  let μ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 => μ₁
  let e2 : Choices.Shift J → (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) := fun s =>
    MeasurableEquiv.piCongrRight fun c => shiftEquiv1 J (if c = 0 then s.1 else s.2)
  have hμ₂ : μ₂ = (((2 : ℝ≥0∞) ^ J) ^ 2)⁻¹ • ∑ s : Choices.Shift J, Measure.map (e2 s) μ₂ := by
    have h := measure_pi_eq_avg_map
      (μ := fun _ : Fin 2 => μ₁)
      (c := fun _ : Fin 2 => ((2 : ℝ≥0∞) ^ J)⁻¹)
      (e := fun (_ : Fin 2) (k : Fin (2 ^ J)) => shiftEquiv1 J k)
      (fun _ => unitLaw_eq_avg_map J)
    have hcoeff : (∏ _ : Fin 2, ((2 : ℝ≥0∞) ^ J)⁻¹) = (((2 : ℝ≥0∞) ^ J) ^ 2)⁻¹ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.inv_pow]
    let eqv : Choices.Shift J ≃ (Fin 2 → Fin (2 ^ J)) :=
      { toFun := fun s c => if c = 0 then s.1 else s.2
        invFun := fun f => (f 0, f 1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun f => by
          funext c
          fin_cases c <;> rfl }
    have hsum : (∑ f : Fin 2 → Fin (2 ^ J),
          Measure.map (MeasurableEquiv.piCongrRight fun c => shiftEquiv1 J (f c)) μ₂) =
        ∑ s : Choices.Shift J, Measure.map (e2 s) μ₂ :=
      (Fintype.sum_equiv eqv.symm _ _ fun f => by
        congr 1
        ext x c
        change shiftEquiv1 J (f c) (x c) = shiftEquiv1 J (if c = 0 then f 0 else f 1) (x c)
        fin_cases c <;> rfl)
    exact h.trans (by rw [hcoeff, hsum])
  have h := measure_pi_eq_avg_map
    (μ := fun _ : Fin n => μ₂)
    (c := fun _ : Fin n => (((2 : ℝ≥0∞) ^ J) ^ 2)⁻¹)
    (e := fun (_ : Fin n) (s : Choices.Shift J) => e2 s)
    (fun _ => hμ₂)
  simpa [tailLaw, μ₂, μ₁, e2, shiftEquiv] using h

theorem lintegral_shift_avg (n J : ℕ) (F : Tail n → ℝ) (hFm : Measurable F) (hF0 : ∀ t, 0 ≤ F t) :
    (∫⁻ t, ENNReal.ofReal (∑ a : Fin n → Choices.Shift J,
        (∏ l : Fin n, Choices.uniform (a l)) * F (shiftEquiv n J a t)) ∂tailLaw n) =
      ∫⁻ t, ENNReal.ofReal (F t) ∂tailLaw n := by
  have hu : ∀ a : Fin n → Choices.Shift J,
      ∏ l : Fin n, Choices.uniform (a l) = ((((2 : ℝ) ^ J) ^ 2)⁻¹) ^ n := by
    intro a
    simp [Choices.uniform]
  have hof : ENNReal.ofReal (((((2 : ℝ) ^ J) ^ 2)⁻¹) ^ n) = (((((2 : ℝ≥0∞) ^ J) ^ 2)⁻¹) ^ n) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpt : ∀ t : Tail n,
      ENNReal.ofReal (∑ a : Fin n → Choices.Shift J,
          (∏ l : Fin n, Choices.uniform (a l)) * F (shiftEquiv n J a t)) =
        ∑ a : Fin n → Choices.Shift J,
          (((((2 : ℝ≥0∞) ^ J) ^ 2)⁻¹) ^ n) * ENNReal.ofReal (F (shiftEquiv n J a t)) := by
    intro t
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hu, ENNReal.ofReal_mul (by positivity), hof]
    · intro a _
      rw [hu]
      exact mul_nonneg (by positivity) (hF0 _)
  simp_rw [hpt]
  rw [lintegral_finsetSum (s := Finset.univ)
    (f := fun (a : Fin n → Choices.Shift J) (t : Tail n) =>
      (((((2 : ℝ≥0∞) ^ J) ^ 2)⁻¹) ^ n) * ENNReal.ofReal (F (shiftEquiv n J a t)))
    (fun a _ => measurable_const.mul
      (ENNReal.measurable_ofReal.comp (hFm.comp (shiftEquiv n J a).measurable)))]
  have hpull : ∀ a : Fin n → Choices.Shift J,
      ∫⁻ t, (((((2 : ℝ≥0∞) ^ J) ^ 2)⁻¹) ^ n) * ENNReal.ofReal (F (shiftEquiv n J a t)) ∂tailLaw n =
        (((((2 : ℝ≥0∞) ^ J) ^ 2)⁻¹) ^ n) *
          ∫⁻ t, ENNReal.ofReal (F t) ∂Measure.map (shiftEquiv n J a) (tailLaw n) := by
    intro a
    rw [lintegral_const_mul (f := fun t => ENNReal.ofReal (F (shiftEquiv n J a t))) _
      (ENNReal.measurable_ofReal.comp (hFm.comp (shiftEquiv n J a).measurable)),
      lintegral_map_equiv (fun t => ENNReal.ofReal (F t)) (shiftEquiv n J a)]
  simp_rw [hpull]
  rw [← Finset.mul_sum, ← lintegral_finsetSum_measure, ← smul_eq_mul, ← lintegral_smul_measure,
    ← tailLaw_eq_avg_map n J]

def tailProj {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : Tail n₂ → Tail n₁ :=
  fun t l => t ⟨l.1, lt_of_lt_of_le l.2 h⟩

theorem measurable_tailProj {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : Measurable (tailProj h) :=
  measurable_pi_iff.mpr fun l => measurable_pi_apply (⟨l.1, lt_of_lt_of_le l.2 h⟩ : Fin n₂)

theorem map_tailProj {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    Measure.map (tailProj h) (tailLaw n₂) = tailLaw n₁ := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ico]⟩
  let μ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 => μ₁
  have hμ₂_univ : μ₂ Set.univ = 1 := measure_univ
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_tailProj h) (MeasurableSet.univ_pi hs)]
  let s' : Fin n₂ → Set (Fin 2 → ℝ) := fun l => if hl : l.1 < n₁ then s ⟨l.1, hl⟩ else Set.univ
  have hpre : tailProj h ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext t
    simp only [Set.mem_preimage, Set.mem_univ_pi, tailProj, s']
    constructor
    · intro ht l
      split_ifs with hl
      · exact ht ⟨l.1, hl⟩
      · exact Set.mem_univ _
    · intro ht l
      have := ht ⟨l.1, lt_of_lt_of_le l.2 h⟩
      simpa [l.2] using this
  rw [hpre]
  change (Measure.pi fun _ : Fin n₂ => μ₂) (Set.univ.pi s') = ∏ l : Fin n₁, μ₂ (s l)
  rw [Measure.pi_pi]
  let S : Finset (Fin n₂) := Finset.univ.filter fun l => l.1 < n₁
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  · symm
    refine Finset.prod_nbij (fun l : Fin n₁ => (⟨l.1, lt_of_lt_of_le l.2 h⟩ : Fin n₂))
      (fun l _ => by simp [S, l.2])
      (fun a _ b _ hab => Fin.ext (congrArg (Fin.val : Fin n₂ → ℕ) hab))
      (fun l hl => ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun l _ => by simp [s', l.2])
  · intro l _ hl
    have hnot : ¬ l.1 < n₁ := by simpa [S] using hl
    simp [s', hnot, hμ₂_univ]

theorem tailMean_comp_proj {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (G : Tail n₁ → ℝ)
    (hGm : Measurable G) (hG0 : ∀ t, 0 ≤ G t) :
    tailMean (fun t => G (tailProj h t)) = tailMean G := by
  have _ := hG0
  unfold tailMean
  have h1 := lintegral_map (μ := tailLaw n₂) (ENNReal.measurable_ofReal.comp hGm)
    (measurable_tailProj h)
  rw [map_tailProj h] at h1
  exact congrArg ENNReal.toReal h1.symm

theorem sum_prD_marginal {n₁ n₂ R : ℕ} {δK : ℝ} (h : n₁ ≤ n₂) (hδ : 0 < δK) (hR : 1 ≤ R)
    (G : (Fin n₁ → Fin R) → ℝ) :
    ∑ d : Fin n₂ → Fin R,
        (∏ l : Fin n₂, Rectangles.prD δK R (d l)) * G (fun l => d ⟨l.1, lt_of_lt_of_le l.2 h⟩) =
      ∑ d : Fin n₁ → Fin R, (∏ l : Fin n₁, Rectangles.prD δK R (d l)) * G d := by
  let eIdx : Fin n₁ ⊕ Fin (n₂ - n₁) ≃ Fin n₂ :=
    { toFun := Sum.elim (fun l => ⟨l.1, lt_of_lt_of_le l.2 h⟩) (fun l => ⟨n₁ + l.1, by omega⟩)
      invFun := fun l => if hl : l.1 < n₁ then Sum.inl ⟨l.1, hl⟩ else Sum.inr ⟨l.1 - n₁, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl l => simp [l.2]
        | inr l =>
          have hnot : ¬ n₁ + l.1 < n₁ := by omega
          simp [hnot]
      right_inv := fun l => by
        dsimp only
        split_ifs with hl
        · rfl
        · simp only [Sum.elim_inr]
          exact Fin.ext (show n₁ + (l.1 - n₁) = l.1 by omega) }
  let e : (Fin n₁ → Fin R) × (Fin (n₂ - n₁) → Fin R) ≃ (Fin n₂ → Fin R) :=
    { toFun := fun p l =>
        if hl : l.1 < n₁ then p.1 ⟨l.1, hl⟩ else p.2 ⟨l.1 - n₁, by omega⟩
      invFun := fun d =>
        (fun l => d ⟨l.1, lt_of_lt_of_le l.2 h⟩, fun l => d ⟨n₁ + l.1, by omega⟩)
      left_inv := fun ⟨d₁, d₂⟩ => by
        ext l
        · simp [l.2]
        · have hnot : ¬ n₁ + l.1 < n₁ := by omega
          simp [hnot]
      right_inv := fun d => by
        funext l
        dsimp only
        split_ifs with hl
        · rfl
        · congr 1
          exact Fin.ext (show n₁ + (l.1 - n₁) = l.1 by omega) }
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  have hproj : ∀ d₂ : Fin (n₂ - n₁) → Fin R,
      (fun l : Fin n₁ => e (d₁, d₂) ⟨l.1, lt_of_lt_of_le l.2 h⟩) = d₁ := by
    intro d₂
    funext l
    simp [e, l.2]
  have hprod : ∀ d₂ : Fin (n₂ - n₁) → Fin R,
      (∏ l : Fin n₂, Rectangles.prD δK R (e (d₁, d₂) l)) =
        (∏ l : Fin n₁, Rectangles.prD δK R (d₁ l)) *
          (∏ l : Fin (n₂ - n₁), Rectangles.prD δK R (d₂ l)) := by
    intro d₂
    rw [← Fintype.prod_equiv eIdx _ _ fun x => rfl, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun l _ => ?_
      simp [eIdx, e, l.2]
    · refine Finset.prod_congr rfl fun l _ => ?_
      have hnot : ¬ n₁ + l.1 < n₁ := by omega
      simp [eIdx, e, hnot]
  simp_rw [hproj, hprod, mul_right_comm _ (∏ l : Fin (n₂ - n₁), Rectangles.prD δK R _),
    ← Finset.mul_sum]
  have hsum2 : (∑ d₂ : Fin (n₂ - n₁) → Fin R, ∏ l : Fin (n₂ - n₁), Rectangles.prD δK R (d₂ l)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin (n₂ - n₁)) (r : Fin R) => Rectangles.prD δK R r)]
    simp [Choices.sum_prD_fin hδ hR]
  rw [hsum2, mul_one]

end Halving.Process
