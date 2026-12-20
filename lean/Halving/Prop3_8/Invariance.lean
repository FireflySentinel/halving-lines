module

public import Halving.Prop3_8.Measurable

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace Halving.Prop3_8

open Process SlopeTree TreeInput Packing

private theorem shift_eq_zero {n J : ℕ} (hJ : J = 0) (a : Fin n → Choices.Shift J) :
    a = fun _ => (⟨0, Nat.two_pow_pos J⟩, ⟨0, Nat.two_pow_pos J⟩) := by
  funext l
  have hpow : 2 ^ J = 1 := by simp [hJ]
  apply Prod.ext <;> apply Fin.ext
  · have hlt := (a l).1.isLt
    omega
  · have hlt := (a l).2.isLt
    omega

private theorem conditionalH_eq_sum_zeroJ (Q : HorizontalSubdivision) (hJ : Q.params.J = 0) :
    letI : NeZero Q.length := ⟨Q.length_ne⟩
    Q.conditionalH =
      ∑ d : Fin Q.length → Fin Q.params.nR,
        (∏ l : Fin Q.length, Rectangles.prD Q.params.δK Q.params.nR (d l)) *
          Packing.Hsum (hyp_A (fam Q.M Q.seg Q.params Q.length
            (d, fun _ => (⟨0, Nat.two_pow_pos Q.params.J⟩, ⟨0, Nat.two_pow_pos Q.params.J⟩)))
            rfl Q.A_ge_one) Q.length := by
  have : NeZero Q.length := ⟨Q.length_ne⟩
  unfold HorizontalSubdivision.conditionalH Packing.avg Choices.wθ
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  set a0 : Fin Q.length → Choices.Shift Q.params.J :=
    fun _ => (⟨0, Nat.two_pow_pos Q.params.J⟩, ⟨0, Nat.two_pow_pos Q.params.J⟩)
  rw [Finset.sum_eq_single a0]
  · have hu : (∏ l : Fin Q.length, Choices.uniform (a0 l)) = 1 := by
      simp [Choices.uniform, hJ]
    rw [hu, mul_one]
  · intro a _ ha
    exact absurd (shift_eq_zero hJ a) ha
  · intro h
    exact absurd (Finset.mem_univ a0) h

theorem H_eq_zeroJ (Q : HorizontalSubdivision)
    (hb0 : 1 ≤ Q.params.b0) (hδ : 0 < Q.params.δK) (hR : 1 ≤ Q.params.nR) :
    Q.H = { Q with params := { Q.params with J := 0 } }.H := by
  have : NeZero Q.length := ⟨Q.length_ne⟩
  let Q₀ : HorizontalSubdivision := { Q with params := { Q.params with J := 0 } }
  let pD : (Fin Q.length → Fin Q.params.nR) → ℝ :=
    fun d => ∏ l : Fin Q.length, Rectangles.prD Q.params.δK Q.params.nR (d l)
  have hpD : ∀ d, 0 ≤ pD d := fun d =>
    Finset.prod_nonneg fun l _ => (Rectangles.prD_pos hδ hR _).le
  let pU : (Fin Q.length → Choices.Shift Q.params.J) → ℝ :=
    fun a => ∏ l : Fin Q.length, Choices.uniform (a l)
  have hpU : ∀ a, 0 ≤ pU a := fun a =>
    Finset.prod_nonneg fun l _ => by unfold Choices.uniform; positivity
  let a0 : Fin Q.length → Choices.Shift 0 :=
    fun _ => (⟨0, Nat.two_pow_pos 0⟩, ⟨0, Nat.two_pow_pos 0⟩)
  let G : (Fin Q.length → Fin Q.params.nR) → (Fin Q.length → Choices.Shift Q.params.J) → Tail Q.length → ℝ :=
    fun d a t =>
      Packing.Hsum (hyp_A (fam Q.M Q.seg { Q.params with tail := fun l => if h : l < Q.length then t ⟨l, h⟩ else 0 }
        Q.length (d, a)) rfl Q.A_ge_one) Q.length
  let F : (Fin Q.length → Fin Q.params.nR) → Tail Q.length → ℝ :=
    fun d t =>
      Packing.Hsum (hyp_A (fam Q.M Q.seg { Q.params with J := 0, tail := fun l => if h : l < Q.length then t ⟨l, h⟩ else 0 }
        Q.length (d, a0)) rfl Q.A_ge_one) Q.length
  have hGm : ∀ d a, Measurable (G d a) := fun d a =>
    measurable_Hsum Q.M Q.seg Q.params Q.length Q.A_ge_one hb0 (d, a)
  have hG0 : ∀ d a t, 0 ≤ G d a t := fun d a t => Packing.Hsum_nonneg _ Q.length
  have hFm : ∀ d, Measurable (F d) := fun d =>
    measurable_Hsum Q.M Q.seg { Q.params with J := 0 } Q.length Q.A_ge_one hb0 (d, a0)
  have hF0 : ∀ d t, 0 ≤ F d t := fun d t => Packing.Hsum_nonneg _ Q.length
  have hQ_eq : ∀ t : Tail Q.length,
      (Q.withTail t).conditionalH =
        ∑ d : Fin Q.length → Fin Q.params.nR,
          pD d * ∑ a : Fin Q.length → Choices.Shift Q.params.J, pU a * G d a t := by
    intro t
    unfold HorizontalSubdivision.conditionalH HorizontalSubdivision.withTail Packing.avg Choices.wθ
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [pD, pU, G]
    ring
  have hQ₀_eq : ∀ t : Tail Q.length,
      (Q₀.withTail t).conditionalH =
        ∑ d : Fin Q.length → Fin Q.params.nR, pD d * F d t := by
    intro t
    exact conditionalH_eq_sum_zeroJ (Q₀.withTail t) rfl
  change tailMean (fun t : Tail Q.length => (Q.withTail t).conditionalH) =
    tailMean (fun t : Tail Q.length => (Q₀.withTail t).conditionalH)
  unfold tailMean
  congr 1
  have hL : ∀ t : Tail Q.length,
      ENNReal.ofReal ((Q.withTail t).conditionalH) =
        ∑ d : Fin Q.length → Fin Q.params.nR,
          ENNReal.ofReal (pD d) * ENNReal.ofReal (∑ a : Fin Q.length → Choices.Shift Q.params.J, pU a * G d a t) := by
    intro t
    rw [hQ_eq t, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [ENNReal.ofReal_mul (hpD d)]
    · intro d _
      exact mul_nonneg (hpD d) (Finset.sum_nonneg fun a _ => mul_nonneg (hpU a) (hG0 d a t))
  have hR_pt : ∀ t : Tail Q.length,
      ENNReal.ofReal ((Q₀.withTail t).conditionalH) =
        ∑ d : Fin Q.length → Fin Q.params.nR,
          ENNReal.ofReal (pD d) * ENNReal.ofReal (F d t) := by
    intro t
    rw [hQ₀_eq t, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [ENNReal.ofReal_mul (hpD d)]
    · intro d _
      exact mul_nonneg (hpD d) (hF0 d t)
  simp_rw [hL, hR_pt]
  have hInnerM : ∀ d : Fin Q.length → Fin Q.params.nR,
      Measurable fun t : Tail Q.length =>
        ENNReal.ofReal (∑ a : Fin Q.length → Choices.Shift Q.params.J, pU a * G d a t) := fun d =>
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_sum Finset.univ fun a _ => measurable_const.mul (hGm d a))
  rw [lintegral_finsetSum (s := Finset.univ)
      (f := fun d t => ENNReal.ofReal (pD d) *
        ENNReal.ofReal (∑ a : Fin Q.length → Choices.Shift Q.params.J, pU a * G d a t))
      (fun d _ => measurable_const.mul (hInnerM d)),
    lintegral_finsetSum (s := Finset.univ)
      (f := fun d t => ENNReal.ofReal (pD d) * ENNReal.ofReal (F d t))
      (fun d _ => measurable_const.mul (ENNReal.measurable_ofReal.comp (hFm d)))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [lintegral_const_mul _ (hInnerM d),
    lintegral_const_mul (f := fun t => ENNReal.ofReal (F d t)) _
      (ENNReal.measurable_ofReal.comp (hFm d))]
  refine congrArg (ENNReal.ofReal (pD d) * ·) ?_
  have hae : (fun t : Tail Q.length =>
        ENNReal.ofReal (∑ a : Fin Q.length → Choices.Shift Q.params.J, pU a * G d a t)) =ᵐ[tailLaw Q.length]
      (fun t : Tail Q.length =>
        ENNReal.ofReal (∑ a : Fin Q.length → Choices.Shift Q.params.J,
          pU a * F d (shiftEquiv Q.length Q.params.J a t))) := by
    filter_upwards [tailLaw_ae_Ico Q.length] with t ht
    refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun a _ => ?_)
    exact congrArg (pU a * ·) (Hsum_shift_eq Q.M Q.seg Q.params Q.length Q.A_ge_one d a t ht)
  rw [lintegral_congr_ae hae]
  exact lintegral_shift_avg Q.length Q.params.J (F d) (hFm d) (hF0 d)

theorem H_eq_length_le (Q₁ Q₂ : HorizontalSubdivision)
    (hM : Q₁.M = Q₂.M) (hseg : Q₁.seg = Q₂.seg) (hPa : Q₁.params = Q₂.params)
    (hJ : Q₁.params.J = 0) (hb0 : 1 ≤ Q₁.params.b0) (hδ : 0 < Q₁.params.δK) (hR : 1 ≤ Q₁.params.nR)
    (hle : Q₁.length ≤ Q₂.length)
    (hn1 : ∀ g, (pth Q₁.M Q₁.seg g).nM < bM Q₁.seg.o Q₁.seg.K Q₁.length) :
    Q₂.H = Q₁.H := by
  rcases Q₁ with ⟨M₁, seg₁, Pa₁, n₁, hn₁_ne, hA₁⟩
  rcases Q₂ with ⟨M₂, seg₂, Pa₂, n₂, hn₂_ne, hA₂⟩
  dsimp only at hM hseg hPa hJ hb0 hδ hR hle hn1 ⊢
  subst hM hseg hPa
  have : NeZero n₁ := ⟨hn₁_ne⟩
  have : NeZero n₂ := ⟨hn₂_ne⟩
  let Q₁ : HorizontalSubdivision := ⟨M₁, seg₁, Pa₁, n₁, hn₁_ne, hA₁⟩
  let Q₂ : HorizontalSubdivision := ⟨M₁, seg₁, Pa₁, n₂, hn₂_ne, hA₂⟩
  change Q₂.H = Q₁.H
  have hpt : ∀ t : Tail n₂, (Q₂.withTail t).conditionalH = (Q₁.withTail (tailProj hle t)).conditionalH := by
    intro t
    rw [conditionalH_eq_sum_zeroJ (Q₂.withTail t) hJ,
      conditionalH_eq_sum_zeroJ (Q₁.withTail (tailProj hle t)) hJ]
    have hstep : ∀ d : Fin n₂ → Fin Pa₁.nR,
        Packing.Hsum (hyp_A (fam M₁ seg₁ { Pa₁ with tail := fun l => if h : l < n₂ then t ⟨l, h⟩ else 0 } n₂
          (d, fun _ => (⟨0, Nat.two_pow_pos Pa₁.J⟩, ⟨0, Nat.two_pow_pos Pa₁.J⟩))) rfl hA₂) n₂ =
        Packing.Hsum (hyp_A (fam M₁ seg₁ { Pa₁ with tail := fun l => if h : l < n₁ then tailProj hle t ⟨l, h⟩ else 0 } n₁
          (fun l => d ⟨l.1, lt_of_lt_of_le l.2 hle⟩,
            fun _ => (⟨0, Nat.two_pow_pos Pa₁.J⟩, ⟨0, Nat.two_pow_pos Pa₁.J⟩))) rfl hA₁) n₁ := fun d =>
      Hsum_length_eq M₁ seg₁ Pa₁ hle hA₁ hJ hn1 d t
    simp_rw [HorizontalSubdivision.withTail]
    dsimp only [Q₁, Q₂]
    simp_rw [hstep]
    exact sum_prD_marginal hle hδ hR fun d₁ =>
      Packing.Hsum (hyp_A (fam M₁ seg₁ { Pa₁ with tail := fun l => if h : l < n₁ then tailProj hle t ⟨l, h⟩ else 0 } n₁
        (d₁, fun _ => (⟨0, Nat.two_pow_pos Pa₁.J⟩, ⟨0, Nat.two_pow_pos Pa₁.J⟩))) rfl hA₁) n₁
  have hQ₁m : Measurable fun t₁ : Tail n₁ => (Q₁.withTail t₁).conditionalH := by
    unfold HorizontalSubdivision.conditionalH HorizontalSubdivision.withTail Packing.avg
    dsimp only [Q₁]
    exact Finset.measurable_sum Finset.univ fun ω _ =>
      measurable_const.mul (measurable_Hsum M₁ seg₁ Pa₁ n₁ hA₁ hb0 ω)
  have hQ₁0 : ∀ t₁ : Tail n₁, 0 ≤ (Q₁.withTail t₁).conditionalH := fun t₁ => by
    unfold HorizontalSubdivision.conditionalH
    exact Packing.avg_nonneg (Choices.wθ_nonneg hδ hR) fun ω => Packing.Hsum_nonneg _ n₁
  unfold HorizontalSubdivision.H
  simp_rw [hpt]
  exact tailMean_comp_proj hle (fun t₁ : Tail n₁ => (Q₁.withTail t₁).conditionalH) hQ₁m hQ₁0

theorem H_eq_canonical (Q : HorizontalSubdivision)
    (hb0 : 1 ≤ Q.params.b0) (hδ : 0 < Q.params.δK) (hR : 1 ≤ Q.params.nR) (hK : 1 ≤ Q.seg.K)
    (hn : ∀ g, (pth Q.M Q.seg g).nM < bM Q.seg.o Q.seg.K Q.length) :
    Q.H = ({
      M := Q.M
      seg := Q.seg
      params := { Q.params with J := 0, tail := 0 }
      length := canonicalLength Q.M Q.seg
      length_ne := Nat.succ_ne_zero _
      A_ge_one := Q.A_ge_one } : HorizontalSubdivision).H := by
  let Q₀ : HorizontalSubdivision := { Q with params := { Q.params with J := 0, tail := 0 } }
  let Q_canon : HorizontalSubdivision :=
    { M := Q.M, seg := Q.seg, params := { Q.params with J := 0, tail := 0 },
      length := canonicalLength Q.M Q.seg, length_ne := Nat.succ_ne_zero _,
      A_ge_one := Q.A_ge_one }
  let Q_max : HorizontalSubdivision :=
    { M := Q.M, seg := Q.seg, params := { Q.params with J := 0, tail := 0 },
      length := max Q.length (canonicalLength Q.M Q.seg),
      length_ne := ne_of_gt (lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)),
      A_ge_one := Q.A_ge_one }
  have h1 : Q.H = Q₀.H := H_eq_zeroJ Q hb0 hδ hR
  have h2 : Q_max.H = Q₀.H :=
    H_eq_length_le Q₀ Q_max rfl rfl rfl rfl hb0 hδ hR (le_max_left _ _) hn
  have h3 : Q_max.H = Q_canon.H :=
    H_eq_length_le Q_canon Q_max rfl rfl rfl rfl hb0 hδ hR (le_max_right _ _)
      (canonicalLength_spec Q.M Q.seg hK)
  exact h1.trans (h2.symm.trans h3)

end Halving.Prop3_8
