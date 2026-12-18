module

public import Halving.KSetsGeom
public import Halving.Fekete
public import Halving.Core

@[expose] public section

namespace Halving

open Finset

namespace KSets

theorem val_le_of_between {ι : Type*} (C : Sweep ι) {i j : ι} {s₁ u s₂ : ℝ} (h1 : s₁ ≤ u)
    (h2 : u ≤ s₂) (a : C.val i s₁ ≤ C.val j s₁) (b : C.val i s₂ ≤ C.val j s₂) :
    C.val i u ≤ C.val j u := by
  simp only [Sweep.val] at a b ⊢
  rcases h1.lt_or_eq with h | h
  · have key : (s₂ - s₁) * ((u * C.x j - C.y j) - (u * C.x i - C.y i)) =
        (s₂ - u) * ((s₁ * C.x j - C.y j) - (s₁ * C.x i - C.y i)) +
          (u - s₁) * ((s₂ * C.x j - C.y j) - (s₂ * C.x i - C.y i)) := by ring
    have hr : 0 ≤ (s₂ - u) * ((s₁ * C.x j - C.y j) - (s₁ * C.x i - C.y i)) +
        (u - s₁) * ((s₂ * C.x j - C.y j) - (s₂ * C.x i - C.y i)) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
    rw [← key] at hr
    by_contra hc
    have : (s₂ - s₁) * ((u * C.x j - C.y j) - (u * C.x i - C.y i)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  · subst h
    exact a

theorem card_le_of_above {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (hf : Function.Injective f)
    {B X : Finset ι} {c : ℕ} (hBX : B ⊆ X)
    (h : ∀ i ∈ B, (X.filter fun j => f i < f j).card + 1 ≤ c) : B.card ≤ c := by
  rcases B.eq_empty_or_nonempty with hB | hB
  · rw [hB, card_empty]
    exact Nat.zero_le _
  obtain ⟨i, hi, hmin⟩ := B.exists_min_image f hB
  have hsub : B ⊆ insert i (X.filter fun j => f i < f j) := by
    intro j hj
    rcases eq_or_ne j i with rfl | hji
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_filter.mpr ⟨hBX hj, lt_of_le_of_ne (hmin j hj) ?_⟩)
      intro e
      exact hji (hf e).symm
  calc B.card ≤ (insert i (X.filter fun j => f i < f j)).card := card_le_card hsub
    _ ≤ (X.filter fun j => f i < f j).card + 1 := card_insert_le _ _
    _ ≤ c := h i hi

theorem card_marked_sdiff {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Sweep ι) {k r : ℕ}
    (hk : k ≤ Fintype.card ι) (hr : k ≤ r ∨ Fintype.card ι - k ≤ r) {s s' : ℝ}
    (hs : C.Generic s) (hs' : C.Generic s') :
    (C.marked k s \ C.marked k s').card ≤ r := by
  have h1 : (C.marked k s).card = k := by rw [C.card_marked hs]; exact min_eq_left hk
  have h2 : (C.marked k s').card = k := by rw [C.card_marked hs']; exact min_eq_left hk
  have e1 : (C.marked k s \ C.marked k s').card ≤ k := (card_le_card sdiff_subset).trans h1.le
  have e2 : (C.marked k s \ C.marked k s').card ≤ Fintype.card ι - k := by
    calc (C.marked k s \ C.marked k s').card ≤ (C.marked k s')ᶜ.card :=
          card_le_card fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
      _ = Fintype.card ι - k := by rw [card_compl, h2]
  omega

def Fresh {ι : Type*} [Fintype ι] (C : Sweep ι) (k : ℕ) (s₀ u v : ℝ) (i : ι) : Prop :=
  C.Active k u v i ∧
    ∀ s, C.Generic s → s₀ ≤ s → s ≤ u → (i ∈ C.marked k s ↔ i ∈ C.marked k s₀)

theorem not_active_of_fresh {ι : Type*} [Fintype ι] (C : Sweep ι) {k : ℕ} {s₀ u v u' v' : ℝ}
    {i : ι} (h0 : s₀ ≤ u) (hvu : v ≤ u') (hf : Fresh C k s₀ u' v' i) : ¬ C.Active k u v i := by
  rintro ⟨s, t, hus, hsv, hut, htv, hs, ht, his, hit⟩
  have h1 := hf.2 s hs (h0.trans hus) (hsv.trans hvu)
  have h2 := hf.2 t ht (h0.trans hut) (htv.trans hvu)
  exact hit (h2.mpr (h1.mp his))

open Classical in
theorem activity_le_fresh {ι : Type*} [Fintype ι] (C : Sweep ι) {k r : ℕ}
    (hk : k ≤ Fintype.card ι) (hr : k ≤ r ∨ Fintype.card ι - k ≤ r) {s₀ u v : ℝ}
    (hs₀ : C.Generic s₀) (hu : C.Generic u) :
    C.activity k u v ≤ (univ.filter fun i => Fresh C k s₀ u v i).card + 4 * r := by
  set M₀ := C.marked k s₀ with hM₀
  set Act := univ.filter fun i => C.Active k u v i with hAct
  set B := Act.filter fun i => ¬ Fresh C k s₀ u v i with hB
  have hAeq : C.activity k u v = Act.card := rfl
  have hsplit : Act.card ≤ (univ.filter fun i => Fresh C k s₀ u v i).card + B.card := by
    have h1 : (Act.filter fun i => Fresh C k s₀ u v i).card + B.card = Act.card :=
      card_filter_add_card_filter_not _
    have hsub : Act.filter (fun i => Fresh C k s₀ u v i) ⊆
        univ.filter fun i => Fresh C k s₀ u v i :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    have h2 := card_le_card hsub
    omega
  have hBmem : ∀ i ∈ B, C.Active k u v i ∧ ∃ s₁, C.Generic s₁ ∧ s₀ ≤ s₁ ∧ s₁ ≤ u ∧
      ¬ (i ∈ C.marked k s₁ ↔ i ∈ M₀) := by
    intro i hi
    obtain ⟨hiA, hiF⟩ := mem_filter.mp hi
    have hact : C.Active k u v i := (mem_filter.mp hiA).2
    refine ⟨hact, ?_⟩
    by_contra hc
    push Not at hc
    exact hiF ⟨hact, fun s hs h1 h2 => hc s hs h1 h2⟩
  have hB1 : (B.filter fun i => i ∉ M₀).card ≤ 2 * r := by
    refine card_le_of_above (fun i => C.val i u) hu (X := M₀ᶜ)
      (fun i hi => mem_compl.mpr (mem_filter.mp hi).2) ?_
    intro i hi
    show (M₀ᶜ.filter fun j => C.val i u < C.val j u).card + 1 ≤ 2 * r
    obtain ⟨hiB, hiM⟩ := mem_filter.mp hi
    obtain ⟨⟨s, t, hus, hsv, hut, htv, hs, ht, his, hit⟩, s₁, hs₁, h01, h1u, hne⟩ :=
      hBmem i hiB
    have his₁ : i ∈ C.marked k s₁ := by tauto
    set A₁ := C.marked k s₁ \ M₀ with hA₁
    set A₂ := C.marked k s \ M₀ with hA₂
    have hiA₁ : i ∈ A₁ := mem_sdiff.mpr ⟨his₁, hiM⟩
    have hiA₂ : i ∈ A₂ := mem_sdiff.mpr ⟨his, hiM⟩
    have hsub : (M₀ᶜ.filter fun j => C.val i u < C.val j u) ⊆ A₁.erase i ∪ A₂.erase i := by
      intro j hj
      obtain ⟨hjM, hlt⟩ := mem_filter.mp hj
      have hjM' : j ∉ M₀ := mem_compl.mp hjM
      have hji : j ≠ i := by rintro rfl; exact lt_irrefl _ hlt
      by_cases h1 : C.val i s₁ < C.val j s₁
      · exact mem_union_left _ (mem_erase.mpr ⟨hji,
          mem_sdiff.mpr ⟨C.marked_of_lt his₁ h1, hjM'⟩⟩)
      by_cases h2 : C.val i s < C.val j s
      · exact mem_union_right _ (mem_erase.mpr ⟨hji,
          mem_sdiff.mpr ⟨C.marked_of_lt his h2, hjM'⟩⟩)
      exfalso
      have := val_le_of_between C h1u hus (not_lt.mp h1) (not_lt.mp h2)
      linarith
    have c1 : A₁.card ≤ r := card_marked_sdiff C hk hr hs₁ hs₀
    have c2 : A₂.card ≤ r := card_marked_sdiff C hk hr hs hs₀
    have e1 := card_erase_of_mem hiA₁
    have e2 := card_erase_of_mem hiA₂
    have p1 : 0 < A₁.card := card_pos.mpr ⟨i, hiA₁⟩
    have p2 : 0 < A₂.card := card_pos.mpr ⟨i, hiA₂⟩
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hB2 : (B.filter fun i => i ∈ M₀).card ≤ 2 * r := by
    have hinj : Function.Injective fun i => -C.val i u := fun a b h => hu (neg_inj.mp h)
    refine card_le_of_above (fun i => -C.val i u) hinj (X := M₀)
      (fun i hi => (mem_filter.mp hi).2) ?_
    intro i hi
    show (M₀.filter fun j => -C.val i u < -C.val j u).card + 1 ≤ 2 * r
    obtain ⟨hiB, hiM⟩ := mem_filter.mp hi
    obtain ⟨⟨s, t, hus, hsv, hut, htv, hs, ht, his, hit⟩, s₁, hs₁, h01, h1u, hne⟩ :=
      hBmem i hiB
    have his₁ : i ∉ C.marked k s₁ := by tauto
    set A₁ := M₀ \ C.marked k s₁ with hA₁
    set A₂ := M₀ \ C.marked k t with hA₂
    have hiA₁ : i ∈ A₁ := mem_sdiff.mpr ⟨hiM, his₁⟩
    have hiA₂ : i ∈ A₂ := mem_sdiff.mpr ⟨hiM, hit⟩
    have hsub : (M₀.filter fun j => -C.val i u < -C.val j u) ⊆ A₁.erase i ∪ A₂.erase i := by
      intro j hj
      obtain ⟨hjM, hlt⟩ := mem_filter.mp hj
      have hlt' : C.val j u < C.val i u := by linarith
      have hji : j ≠ i := by rintro rfl; exact lt_irrefl _ hlt'
      by_cases h1 : C.val j s₁ < C.val i s₁
      · refine mem_union_left _ (mem_erase.mpr ⟨hji, mem_sdiff.mpr ⟨hjM, fun hj1 => ?_⟩⟩)
        exact his₁ (C.marked_of_lt hj1 h1)
      by_cases h2 : C.val j t < C.val i t
      · refine mem_union_right _ (mem_erase.mpr ⟨hji, mem_sdiff.mpr ⟨hjM, fun hj1 => ?_⟩⟩)
        exact hit (C.marked_of_lt hj1 h2)
      exfalso
      have := val_le_of_between C h1u hut (not_lt.mp h1) (not_lt.mp h2)
      linarith
    have c1 : A₁.card ≤ r := card_marked_sdiff C hk hr hs₀ hs₁
    have c2 : A₂.card ≤ r := card_marked_sdiff C hk hr hs₀ ht
    have e1 := card_erase_of_mem hiA₁
    have e2 := card_erase_of_mem hiA₂
    have p1 : 0 < A₁.card := card_pos.mpr ⟨i, hiA₁⟩
    have p2 : 0 < A₂.card := card_pos.mpr ⟨i, hiA₂⟩
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hBs : (B.filter fun i => i ∈ M₀).card + (B.filter fun i => i ∉ M₀).card = B.card :=
    card_filter_add_card_filter_not _
  omega

theorem generic_near {ι : Type*} [Fintype ι] (C : Sweep ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ tieSlopes C, ∀ z' ∈ tieSlopes C, z ≠ z' → 2 * δ ≤ |z - z'|) {z : ℝ}
    (hz : z ∈ tieSlopes C) {s : ℝ} (hs : |s - z| = δ) : C.Generic s := by
  apply generic_of_forall_ne
  intro i j _ hab
  have hne : sl C i j ≠ z := by
    intro e
    rw [← hab, e, sub_self, abs_zero] at hs
    linarith
  have := hsep _ (sl_mem_tieSlopes C i j) _ hz hne
  rw [hab, hs] at this
  linarith

theorem one_le_A_mul_activity {N : ℕ} (C : Sweep (Fin N)) (a : ℕ) {g : ℕ} (hg : 1 ≤ g)
    (τ : Fin g → ℝ) (hτ : StrictMono τ) (hτH : ∀ t, τ t ∈ swapSlopes C a) {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ z ∈ tieSlopes C, ∀ z' ∈ tieSlopes C, z ≠ z' → 2 * δ ≤ |z - z'|)
    {U V : ℝ} (hU : C.Generic U) (hUτ : ∀ t, U ≤ τ t - δ) (hτV : ∀ t, τ t + δ ≤ V) :
    (1 : ℝ) ≤ A g * C.activity (a + 1) U V := by
  classical
  have hτF : ∀ t, τ t ∈ tieSlopes C := by
    intro t
    obtain ⟨i, j, -, e⟩ := mem_swapSlopes.mp (hτH t)
    rw [← e]
    exact sl_mem_tieSlopes C i j
  have hlo : ∀ t, |τ t - δ - τ t| = δ := fun t => by
    rw [show τ t - δ - τ t = -δ by ring, abs_neg, abs_of_pos hδ]
  have hhi : ∀ t, |τ t + δ - τ t| = δ := fun t => by
    rw [show τ t + δ - τ t = δ by ring, abs_of_pos hδ]
  have hUV : U ≤ V := by
    have := hUτ ⟨0, hg⟩
    have := hτV ⟨0, hg⟩
    linarith
  obtain ⟨n', D, k', hn', hDgen, hact⟩ := C.exists_restrict (a + 1) hU hUV
  have hCact : ∀ t, 1 ≤ C.activity (a + 1) (τ t - δ) (τ t + δ) := by
    intro t
    obtain ⟨i, j, hv, hs⟩ := mem_swapSlopes.mp (hτH t)
    have hA : C.Active (a + 1) (τ t - δ) (τ t + δ) i := by
      rw [← hs]
      exact hv.active hδ
        (fun r hr => hsep _ (sl_mem_tieSlopes C i r) _ (sl_mem_tieSlopes C i j) hr)
        (fun s hs' => generic_near C hδ hsep (sl_mem_tieSlopes C i j) hs')
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hA⟩⟩
  have hDact : ∀ t, 1 ≤ D.activity k' (τ t - δ) (τ t + δ) := fun t =>
    (hCact t).trans (hact _ _ (hUτ t) (hτV t))
  have hn'pos : 0 < n' := by
    have := (hDact ⟨0, hg⟩).trans (D.activity_le_card k' _ _)
    rw [Fintype.card_fin] at this
    exact this
  let K : Intervals D g :=
    { u := fun t => τ t - δ
      v := fun t => τ t + δ
      gen_u := fun t => hDgen _ (generic_near C hδ hsep (hτF t) (hlo t))
      gen_v := fun t => hDgen _ (generic_near C hδ hsep (hτF t) (hhi t))
      lt := fun t => by linarith
      disj := fun t t' htt => by
        have h1 := hτ htt
        have h2 := hsep _ (hτF t) _ (hτF t') (ne_of_lt h1)
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h1)] at h2
        linarith }
  have hn'0 : (0 : ℝ) < n' := by exact_mod_cast hn'pos
  have hmem : (1 : ℝ) / n' ∈ AValues g := by
    refine ⟨by positivity, n', D, k', K, hn'pos, fun t => ?_⟩
    rw [one_div_mul_cancel hn'0.ne']
    exact_mod_cast hDact t
  have hle := mul_le_mul_of_nonneg_right (le_csSup (AValues_bddAbove hg) hmem) hn'0.le
  rw [one_div_mul_cancel hn'0.ne'] at hle
  rw [← hn']
  exact hle

theorem swapSlopes_card_le_rank {C₀ ρ γ : ℝ} (hC₀ : 0 < C₀) (hρ : 0 < ρ) (hγ : 1 ≤ γ)
    (hργ : ρ * γ = 1) (hA : ∀ m : ℕ, 1 ≤ m → A m ≤ C₀ * (m : ℝ) ^ (-ρ)) {N : ℕ}
    (C : Sweep (Fin N)) {a r : ℕ} (hr1 : 1 ≤ r) (hra : r ≤ a + 1) (hrN : r ≤ N - (a + 1))
    (hr : a + 1 ≤ r ∨ N - (a + 1) ≤ r) :
    ((swapSlopes C a).card : ℝ) ≤ ((8 * C₀) ^ γ + 1) * N * (r : ℝ) ^ (γ - 1) := by
  classical
  have hr2 : 2 * r ≤ N := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  set H := swapSlopes C a with hH
  set m := H.card with hm
  have hx0 : 0 < (8 * C₀ * r) ^ γ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨g, hgdef⟩ : ∃ g, g = ⌈(8 * C₀ * r) ^ γ⌉₊ := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by rw [hgdef]; exact Nat.ceil_pos.mpr hx0
  have hgle : (g : ℝ) ≤ (8 * C₀ * r) ^ γ + 1 := by
    rw [hgdef]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hgge : (8 * C₀ * r) ^ γ ≤ g := by rw [hgdef]; exact Nat.le_ceil _
  have hact8 : ∀ x : ℝ, 0 ≤ x → 1 ≤ A g * x → 8 * r ≤ x := by
    intro x hx h1
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (g : ℝ) ^ ρ := ⟨_, rfl⟩
    have hP0 : 0 < P := by rw [hP]; exact Real.rpow_pos_of_pos hg0 _
    have hneg : (g : ℝ) ^ (-ρ) = P⁻¹ := by rw [hP, Real.rpow_neg hg0.le]
    have hPne : P ≠ 0 := hP0.ne'
    have hPge : 8 * C₀ * r ≤ P := by
      have h2 : ((8 * C₀ * r) ^ γ) ^ ρ ≤ (g : ℝ) ^ ρ :=
        Real.rpow_le_rpow hx0.le hgge hρ.le
      rwa [← Real.rpow_mul (show (0 : ℝ) ≤ 8 * C₀ * r by positivity), mul_comm γ ρ, hργ,
        Real.rpow_one, ← hP] at h2
    have h3 : 1 ≤ C₀ * P⁻¹ * x := by
      have := hA g hg1
      rw [hneg] at this
      exact h1.trans (mul_le_mul_of_nonneg_right this hx)
    have h4 : P ≤ C₀ * x := by
      have h5 := mul_le_mul_of_nonneg_left h3 hP0.le
      have h6 : P * (C₀ * P⁻¹ * x) = C₀ * x := by field_simp
      rw [h6, mul_one] at h5
      exact h5
    have h7 : C₀ * (8 * r) ≤ C₀ * x := by linarith
    exact le_of_mul_le_mul_left h7 hC₀
  obtain ⟨G, hG⟩ : ∃ G, G = m / g := ⟨_, rfl⟩
  have hmain : 4 * r * G ≤ N := by
    rcases Nat.eq_zero_or_pos G with hG0 | hGpos
    · rw [hG0]; simp
    have hGg : G * g ≤ m := by rw [hG]; exact Nat.div_mul_le_self m g
    obtain ⟨ε₁, hε₁, hF⟩ := exists_sep (tieSlopes C)
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε₁ / 2 := ⟨_, rfl⟩
    have hδ : 0 < δ := by rw [hδdef]; positivity
    have hsep : ∀ z ∈ tieSlopes C, ∀ z' ∈ tieSlopes C, z ≠ z' → 2 * δ ≤ |z - z'| := by
      intro z hz z' hz' hzz
      have h2δ : 2 * δ = ε₁ := by rw [hδdef]; ring
      rw [h2δ]
      exact hF z hz z' hz' hzz
    let σ : Fin m → ℝ := fun t => H.orderEmbOfFin hm.symm t
    have hσH : ∀ t, σ t ∈ H := fun t => H.orderEmbOfFin_mem hm.symm t
    have hσmono : StrictMono σ := fun t t' htt => (H.orderEmbOfFin hm.symm).strictMono htt
    have hσF : ∀ t, σ t ∈ tieSlopes C := by
      intro t
      obtain ⟨i, j, -, e⟩ := mem_swapSlopes.mp (hσH t)
      rw [← e]
      exact sl_mem_tieSlopes C i j
    have hσgap : ∀ t t' : Fin m, t < t' → σ t + 2 * δ ≤ σ t' := by
      intro t t' htt
      have h1 := hσmono htt
      have h2 := hsep _ (hσF t) _ (hσF t') (ne_of_lt h1)
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h1)] at h2
      linarith
    have hσle : ∀ t t' : Fin m, t ≤ t' → σ t ≤ σ t' := fun t t' h => hσmono.monotone h
    have hidx : ∀ (j : Fin G) (t : Fin g), (j : ℕ) * g + t < m := by
      intro j t
      have h1 : ((j : ℕ) + 1) * g ≤ G * g := Nat.mul_le_mul_right _ j.2
      have h2 : (t : ℕ) < g := t.2
      rw [add_mul, one_mul] at h1
      omega
    let idx : Fin G → Fin g → Fin m := fun j t => ⟨j * g + t, hidx j t⟩
    let t0 : Fin g := ⟨0, hg1⟩
    let t1 : Fin g := ⟨g - 1, by omega⟩
    let U : Fin G → ℝ := fun j => σ (idx j t0) - δ
    let V : Fin G → ℝ := fun j => σ (idx j t1) + δ
    have hUgen : ∀ j, C.Generic (U j) := fun j =>
      generic_near C hδ hsep (hσF (idx j t0)) (by
        show |σ (idx j t0) - δ - σ (idx j t0)| = δ
        rw [show σ (idx j t0) - δ - σ (idx j t0) = -δ by ring, abs_neg, abs_of_pos hδ])
    have hUτ : ∀ j t, U j ≤ σ (idx j t) - δ := by
      intro j t
      have : σ (idx j t0) ≤ σ (idx j t) := hσle _ _ (by
        show (j : ℕ) * g + 0 ≤ (j : ℕ) * g + t
        omega)
      show σ (idx j t0) - δ ≤ σ (idx j t) - δ
      linarith
    have hτV : ∀ j t, σ (idx j t) + δ ≤ V j := by
      intro j t
      have : σ (idx j t) ≤ σ (idx j t1) := hσle _ _ (by
        show (j : ℕ) * g + t ≤ (j : ℕ) * g + (g - 1)
        have := t.2
        omega)
      show σ (idx j t) + δ ≤ σ (idx j t1) + δ
      linarith
    have hVU : ∀ j j' : Fin G, j < j' → V j ≤ U j' := by
      intro j j' hjj
      have h1 : ((j : ℕ) + 1) * g ≤ (j' : ℕ) * g := Nat.mul_le_mul_right _ hjj
      rw [add_mul, one_mul] at h1
      have := hσgap (idx j t1) (idx j' t0) (by
        show (j : ℕ) * g + (g - 1) < (j' : ℕ) * g + 0
        omega)
      show σ (idx j t1) + δ ≤ σ (idx j' t0) - δ
      linarith
    let j0 : Fin G := ⟨0, hGpos⟩
    let s₀ : ℝ := U j0
    have hs₀U : ∀ j, s₀ ≤ U j := by
      intro j
      have : σ (idx j0 t0) ≤ σ (idx j t0) := hσle _ _ (by
        show 0 * g + 0 ≤ (j : ℕ) * g + 0
        omega)
      show σ (idx j0 t0) - δ ≤ σ (idx j t0) - δ
      linarith
    let F : Fin G → Finset (Fin N) := fun j =>
      univ.filter fun i => Fresh C (a + 1) s₀ (U j) (V j) i
    have hF4 : ∀ j, 4 * r ≤ (F j).card := by
      intro j
      have h1 := one_le_A_mul_activity C a hg1 (fun t => σ (idx j t))
        (fun t t' htt => hσmono (show idx j t < idx j t' by
          show (j : ℕ) * g + t < (j : ℕ) * g + t'
          have : (t : ℕ) < t' := htt
          omega))
        (fun t => hσH _) hδ hsep (hUgen j) (hUτ j) (hτV j)
      have h2 := hact8 _ (Nat.cast_nonneg _) h1
      have h3 := activity_le_fresh C (k := a + 1) (r := r) (s₀ := s₀) (u := U j) (v := V j)
        (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; exact hr)
        (hUgen j0 : C.Generic s₀) (hUgen j)
      have h4 : 8 * r ≤ C.activity (a + 1) (U j) (V j) := by exact_mod_cast h2
      show 4 * r ≤ (univ.filter fun i => Fresh C (a + 1) s₀ (U j) (V j) i).card
      omega
    have hdisj : ∀ j j' : Fin G, j < j' → Disjoint (F j) (F j') := by
      intro j j' hjj
      rw [Finset.disjoint_left]
      intro i hi hi'
      have hf := (mem_filter.mp hi).2
      have hf' := (mem_filter.mp hi').2
      exact not_active_of_fresh C (hs₀U j) (hVU j j' hjj) hf' hf.1
    have hpd : ((univ : Finset (Fin G)) : Set (Fin G)).PairwiseDisjoint F := by
      intro j _ j' _ hjj
      rcases lt_or_gt_of_ne hjj with h | h
      · exact hdisj j j' h
      · exact (hdisj j' j h).symm
    have hsum : ∑ j, (F j).card ≤ N := by
      rw [← card_biUnion hpd]
      calc (univ.biUnion F).card ≤ (univ : Finset (Fin N)).card := card_le_card (subset_univ _)
        _ = N := card_fin N
    have hlow : ∑ _j : Fin G, 4 * r ≤ ∑ j, (F j).card := sum_le_sum fun j _ => hF4 j
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlow
    calc 4 * r * G = G * (4 * r) := by ring
      _ ≤ N := hlow.trans hsum
  have hmG : m < (G + 1) * g := by
    have h1 := Nat.div_add_mod m g
    have h2 := Nat.mod_lt m hg1
    rw [← hG] at h1
    calc m = g * G + m % g := h1.symm
      _ < g * G + g := Nat.add_lt_add_left h2 _
      _ = (G + 1) * g := by ring
  have hGr : ((G : ℝ) + 1) * r ≤ N := by
    have h1 : ((4 * r * G : ℕ) : ℝ) ≤ N := by exact_mod_cast hmain
    have h2 : ((2 * r : ℕ) : ℝ) ≤ N := by exact_mod_cast hr2
    push_cast at h1 h2
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hrγ : (r : ℝ) ^ γ = r * (r : ℝ) ^ (γ - 1) := by
    conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
    rw [Real.rpow_add hr0, Real.rpow_one]
  have hrγ1 : (1 : ℝ) ≤ (r : ℝ) ^ γ := Real.one_le_rpow hr1' (by linarith)
  have hK : 0 ≤ (8 * C₀) ^ γ := Real.rpow_nonneg (by positivity) _
  have hgK : (g : ℝ) ≤ ((8 * C₀) ^ γ + 1) * r * (r : ℝ) ^ (γ - 1) := by
    rw [Real.mul_rpow (show (0 : ℝ) ≤ 8 * C₀ by positivity) hr0.le] at hgle
    rw [mul_assoc, ← hrγ]
    nlinarith
  have hm' : (m : ℝ) ≤ ((G : ℝ) + 1) * g := by exact_mod_cast hmG.le
  have hpow : 0 ≤ (r : ℝ) ^ (γ - 1) := Real.rpow_nonneg hr0.le _
  calc (m : ℝ) ≤ ((G : ℝ) + 1) * g := hm'
    _ ≤ ((G : ℝ) + 1) * (((8 * C₀) ^ γ + 1) * r * (r : ℝ) ^ (γ - 1)) :=
        mul_le_mul_of_nonneg_left hgK (by positivity)
    _ = ((8 * C₀) ^ γ + 1) * (((G : ℝ) + 1) * r) * (r : ℝ) ^ (γ - 1) := by ring
    _ ≤ ((8 * C₀) ^ γ + 1) * N * (r : ℝ) ^ (γ - 1) := by
        apply mul_le_mul_of_nonneg_right _ hpow
        exact mul_le_mul_of_nonneg_left hGr (by positivity)

end KSets

open KSets in
theorem kSets_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S → ∀ k : ℕ, 1 ≤ k → 2 * k ≤ S.card →
      ((kSets S k).card : ℝ) ≤ C * S.card * (k : ℝ) ^ ε := by
  have h1ε : (1 : ℝ) + ε ≠ 0 := by positivity
  obtain ⟨C₀, hC₀, hb⟩ := A_bound_of_core core (ε / (1 + ε)) (by positivity)
  have hρ : 0 < 1 - ε / (1 + ε) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hργ : (1 - ε / (1 + ε)) * (1 + ε) = 1 := by
    rw [one_sub_div h1ε, div_mul_cancel₀ _ h1ε]
    ring
  have hK : 0 ≤ (8 * C₀) ^ (1 + ε) := Real.rpow_nonneg (by positivity) _
  refine ⟨2 * ((8 * C₀) ^ (1 + ε) + 1) + 2, by positivity, fun S hS k hk1 hkn => ?_⟩
  have hn : 0 < S.card := by omega
  obtain ⟨P, hPinj, t, C, hSP, htB, hx, hy⟩ := exists_shear S ((kSets S k).image (sepSlope S k))
  have ht : ∀ T ∈ kSets S k, t ≠ sepSlope S k T := by
    intro T hT e
    apply htB
    rw [e]
    exact mem_image_of_mem _ hT
  have hle := kSets_card_le hS hPinj hSP hx hy ht
  have e1 : 1 + ε - 1 = ε := by ring
  have h1 := swapSlopes_card_le_rank hC₀ hρ (by linarith) hργ hb C (a := k - 1) (r := k)
    hk1 (by omega) (by omega) (by omega)
  have h2 := swapSlopes_card_le_rank hC₀ hρ (by linarith) hργ hb C (a := S.card - k - 1)
    (r := k) hk1 (by omega) (by omega) (by omega)
  rw [e1] at h1 h2
  have hnk : (1 : ℝ) ≤ S.card * (k : ℝ) ^ ε :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn)
      (Real.one_le_rpow (by exact_mod_cast hk1) hε.le)
  have hle' : ((kSets S k).card : ℝ) ≤
      (swapSlopes C (k - 1)).card + 1 + ((swapSlopes C (S.card - k - 1)).card + 1) := by
    exact_mod_cast hle
  nlinarith

end Halving
