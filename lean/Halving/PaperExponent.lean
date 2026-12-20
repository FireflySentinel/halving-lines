module

public import Halving.Core
public import Halving.OAI.Perturbation

@[expose] public section

namespace Halving

open Finset

def Sweep.PaperGeneric {N : ℕ} (C : Sweep (Fin N)) : Prop :=
  ∀ i j a b : Fin N, i < j → a < b →
    (C.y j - C.y i) / (C.x j - C.x i) =
      (C.y b - C.y a) / (C.x b - C.x a) → i = a ∧ j = b

def Sweep.SampleActive {N : ℕ} (C : Sweep (Fin N)) (S : Finset ℝ) (k : ℕ)
    (u v : ℝ) (i : Fin N) : Prop :=
  ∃ s ∈ S, ∃ r ∈ S, u ≤ s ∧ s ≤ v ∧ u ≤ r ∧ r ≤ v ∧
    i ∈ C.marked k s ∧ i ∉ C.marked k r

open Classical in
noncomputable def Sweep.sampleActivity {N : ℕ} (C : Sweep (Fin N))
    (S : Finset ℝ) (k : ℕ) (u v : ℝ) : ℕ :=
  (univ.filter fun i => C.SampleActive S k u v i).card

def PaperAValues (m : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m)
    (S : Finset ℝ),
    C.PaperGeneric ∧ 1 ≤ k ∧ k < N ∧
    (∀ s ∈ S, C.Generic s) ∧
    (∀ t, I.u t ∈ S ∧ I.v t ∈ S) ∧
    ∀ t, a * N ≤ C.sampleActivity S k (I.u t) (I.v t)}

noncomputable def PaperA (m : ℕ) : ℝ := sSup (PaperAValues m)

def PaperPsiValues (m : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m)
    (S : Finset ℝ),
    C.PaperGeneric ∧ 1 ≤ k ∧ k < N ∧
    (∀ s ∈ S, C.Generic s) ∧
    (∀ t, I.u t ∈ S ∧ I.v t ∈ S) ∧
    ∀ t, a * N ≤ ((C.marked k (I.u t)) \ (C.marked k (I.v t))).card}

noncomputable def PaperPsi (m : ℕ) : ℝ := sSup (PaperPsiValues m)

noncomputable def paperExponent : ℝ :=
  sSup ((fun l : ℕ => -Real.log (PaperA l) / Real.log l) '' {l | 2 ≤ l})

private theorem exists_generic_orders {N : ℕ} (C : Sweep (Fin N)) (S : Finset ℝ) :
    ∃ D : Sweep (Fin N), D.PaperGeneric ∧
      ∀ s ∈ S, C.Generic s → D.Generic s ∧
        (∀ k, D.marked k s = C.marked k s) := by
  classical
  let U : Set (Fin N → OAI.PlanarHalving.Point) :=
    {Q | ∀ s : S, ∀ i j, C.val i s < C.val j s →
      (s : ℝ) * (Q i).1 - (Q i).2 < (s : ℝ) * (Q j).1 - (Q j).2}
  have hU : IsOpen U := by
    dsimp only [U]
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro s
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro _
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hCU : (fun i => (C.x i, C.y i)) ∈ U := fun _ _ _ h => h
  obtain ⟨Q, hQ, hQU⟩ :=
    (OAI.PlanarHalving.Perturbation.dense_generic N).exists_mem_open hU ⟨_, hCU⟩
  let D : Sweep (Fin N) :=
    ⟨fun i => (Q i).1, fun i => (Q i).2, fun i j h => by
      by_contra hn; exact hQ.2.1 i j hn h⟩
  refine ⟨D, hQ.2.2.1, fun s hs hgen => ?_⟩
  have hlt : ∀ i j, C.val i s < C.val j s → D.val i s < D.val j s :=
    fun i j h => hQU ⟨s, hs⟩ i j h
  have hgen' : D.Generic s := by
    intro i j h
    by_contra hn
    rcases lt_or_gt_of_ne (fun h' => hn (hgen h')) with h' | h'
    · exact (hlt i j h').ne h
    · exact (hlt j i h').ne h.symm
  refine ⟨hgen', fun k => ?_⟩
  have hord : ∀ i j, D.val i s < D.val j s ↔ C.val i s < C.val j s := by
    intro i j
    refine ⟨fun h => ?_, hlt i j⟩
    by_contra hn
    rcases (not_lt.mp hn).lt_or_eq with h' | h'
    · exact (hlt j i h').not_gt h
    · obtain rfl := hgen h'
      exact (lt_irrefl _ h)
  ext i
  simp only [DFunAux.mem_marked]
  rw [Finset.filter_congr (fun j _ => hord i j)]

private theorem exists_generic_activities {N m : ℕ} (C : Sweep (Fin N))
    (k : ℕ) (I : Intervals C m) :
    ∃ (D : Sweep (Fin N)) (J : Intervals D m) (S : Finset ℝ),
      D.PaperGeneric ∧ (∀ s ∈ S, D.Generic s) ∧
      (∀ t, J.u t ∈ S ∧ J.v t ∈ S) ∧
      (∀ t, D.marked k (J.u t) = C.marked k (I.u t) ∧
        D.marked k (J.v t) = C.marked k (I.v t)) ∧
      ∀ t, C.activity k (I.u t) (I.v t) ≤ D.sampleActivity S k (J.u t) (J.v t) := by
  classical
  have hw : ∀ (t : Fin m) (i : Fin N), ∃ s r : ℝ,
      C.Generic s ∧ C.Generic r ∧
      (C.Active k (I.u t) (I.v t) i →
        I.u t ≤ s ∧ s ≤ I.v t ∧ I.u t ≤ r ∧ r ≤ I.v t ∧
        i ∈ C.marked k s ∧ i ∉ C.marked k r) := by
    intro t i
    by_cases h : C.Active k (I.u t) (I.v t) i
    · obtain ⟨s, r, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      exact ⟨s, r, h5, h6, fun _ => ⟨h1, h2, h3, h4, h7, h8⟩⟩
    · exact ⟨I.u t, I.v t, I.gen_u t, I.gen_v t, fun h' => False.elim (h h')⟩
  choose s r h using hw
  let S : Finset ℝ :=
    univ.image I.u ∪ univ.image I.v ∪
      (univ : Finset (Fin m × Fin N)).image (fun p => s p.1 p.2) ∪
      (univ : Finset (Fin m × Fin N)).image (fun p => r p.1 p.2)
  obtain ⟨D, hD, hd⟩ := exists_generic_orders C S
  have hu : ∀ t, D.Generic (I.u t) := fun t =>
    (hd _ (by simp [S]) (I.gen_u t)).1
  have hv : ∀ t, D.Generic (I.v t) := fun t =>
    (hd _ (by simp [S]) (I.gen_v t)).1
  let J : Intervals D m := ⟨I.u, I.v, hu, hv, I.lt, I.disj⟩
  have hS : ∀ z ∈ S, C.Generic z := by
    intro z hz
    simp only [S, mem_union, mem_image, mem_univ, true_and] at hz
    rcases hz with ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩
    · exact I.gen_u t
    · exact I.gen_v t
    · exact (h p.1 p.2).1
    · exact (h p.1 p.2).2.1
  have hDS : ∀ z ∈ S, D.Generic z := fun z hz => (hd z hz (hS z hz)).1
  refine ⟨D, J, S, hD, hDS, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · change I.u t ∈ S ∧ I.v t ∈ S
    simp [S]
  · exact ⟨(hd _ (by simp [S]) (I.gen_u t)).2 k,
      (hd _ (by simp [S]) (I.gen_v t)).2 k⟩
  unfold Sweep.activity Sweep.sampleActivity
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (h t i).2.2 hi
  have hsS : s t i ∈ S := by
    apply mem_union_left
    apply mem_union_right
    exact mem_image.2 ⟨(t,i), mem_univ _, rfl⟩
  have hrS : r t i ∈ S := by
    apply mem_union_right
    exact mem_image.2 ⟨(t,i), mem_univ _, rfl⟩
  obtain ⟨hgs, hms⟩ := hd _ hsS (h t i).1
  obtain ⟨hgr, hmr⟩ := hd _ hrS (h t i).2.1
  refine ⟨s t i, hsS, r t i, hrS, h1, h2, h3, h4, ?_, ?_⟩
  · rwa [hms]
  · rwa [hmr]

private theorem sampleActivity_le_activity {N : ℕ} (C : Sweep (Fin N))
    (S : Finset ℝ) (hS : ∀ s ∈ S, C.Generic s) (k : ℕ) (u v : ℝ) :
    C.sampleActivity S k u v ≤ C.activity k u v := by
  classical
  unfold Sweep.sampleActivity Sweep.activity
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  obtain ⟨s, hs, r, hr, h1, h2, h3, h4, h5, h6⟩ := hi
  exact ⟨s, r, h1, h2, h3, h4, hS s hs, hS r hr, h5, h6⟩

theorem PaperAValues_eq_AValues {m : ℕ} (hm : 1 ≤ m) : PaperAValues m = AValues m := by
  classical
  ext a
  constructor
  · rintro ⟨ha, N, C, k, I, S, _, hk, hkN, hS, _, hI⟩
    refine ⟨ha, N, C, k, I, by omega, fun t => (hI t).trans ?_⟩
    exact_mod_cast sampleActivity_le_activity C S hS k (I.u t) (I.v t)
  · rintro ⟨ha, N, C, k, I, hN, hI⟩
    rcases ha.eq_or_lt with rfl | ha
    · obtain ⟨D, J, S, hD, hS, hends, _⟩ :=
        exists_generic_activities (DFunAux.paraSweep (m + 1)) 1 (DFunAux.paraIntervals m)
      exact ⟨le_rfl, m + 1, D, 1, J, S, hD, le_rfl, by omega, hS, hends, by simp⟩
    have hact : 0 < C.activity k (I.u ⟨0,hm⟩) (I.v ⟨0,hm⟩) := by
      have h := (mul_pos ha (show 0 < (N : ℝ) by exact_mod_cast hN)).trans_le
        (hI ⟨0,hm⟩)
      exact_mod_cast h
    unfold Sweep.activity at hact
    obtain ⟨i, hi⟩ := card_pos.1 hact
    simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨s, r, _, _, _, _, hs, hr, hmemb, hnotmem⟩ := hi
    have hk : 1 ≤ k := by
      have h := (DFunAux.mem_marked C).1 hmemb
      omega
    have hkN : k < N := by
      have h1 := (DFunAux.mem_marked C).not.1 hnotmem
      have h2 := DFunAux.card_above_lt C r i
      rw [Fintype.card_fin] at h2
      omega
    obtain ⟨D, J, S, hD, hS, hends, _, hJ⟩ := exists_generic_activities C k I
    refine ⟨ha.le, N, D, k, J, S, hD, hk, hkN, hS, hends, fun t => (hI t).trans ?_⟩
    exact_mod_cast hJ t

theorem Proof.PaperA_eq_A {m : ℕ} (hm : 1 ≤ m) : PaperA m = A m := by
  unfold PaperA A
  rw [PaperAValues_eq_AValues hm]

theorem PaperPsiValues_eq_DValues {m : ℕ} (hm : 1 ≤ m) :
    PaperPsiValues m = DValues m := by
  classical
  ext a
  constructor
  · rintro ⟨ha, N, C, k, I, S, _, hk, hkN, hS, _, hI⟩
    exact ⟨ha, N, C, k, I, by omega, hI⟩
  · rintro ⟨ha, N, C, k, I, hN, hI⟩
    rcases ha.eq_or_lt with rfl | ha
    · obtain ⟨D, J, S, hD, hS, hends, _⟩ :=
        exists_generic_activities (DFunAux.paraSweep (m + 1)) 1 (DFunAux.paraIntervals m)
      exact ⟨le_rfl, m + 1, D, 1, J, S, hD, le_rfl, by omega, hS, hends, by simp⟩
    have hdif : 0 < ((C.marked k (I.u ⟨0,hm⟩)) \ (C.marked k (I.v ⟨0,hm⟩))).card := by
      have h := (mul_pos ha (show 0 < (N : ℝ) by exact_mod_cast hN)).trans_le
        (hI ⟨0,hm⟩)
      exact_mod_cast h
    obtain ⟨i, hi⟩ := card_pos.1 hdif
    obtain ⟨hiu, hiv⟩ := mem_sdiff.1 hi
    have hk : 1 ≤ k := by
      have h := (DFunAux.mem_marked C).1 hiu
      omega
    have hkN : k < N := by
      have h1 := (DFunAux.mem_marked C).not.1 hiv
      have h2 := DFunAux.card_above_lt C (I.v ⟨0,hm⟩) i
      rw [Fintype.card_fin] at h2
      omega
    obtain ⟨D, J, S, hD, hS, hends, hmarked, _⟩ := exists_generic_activities C k I
    refine ⟨ha.le, N, D, k, J, S, hD, hk, hkN, hS, hends, fun t => ?_⟩
    rw [(hmarked t).1, (hmarked t).2]
    exact hI t

theorem Proof.PaperPsi_eq_Dfun {m : ℕ} (hm : 1 ≤ m) : PaperPsi m = Dfun m := by
  unfold PaperPsi Dfun
  rw [PaperPsiValues_eq_DValues hm]

theorem Proof.paperExponent_eq_dExp : paperExponent = dExp := by
  unfold paperExponent dExp
  congr 1
  ext x
  constructor <;> rintro ⟨l, hl, rfl⟩ <;>
    exact ⟨l, hl, by dsimp; rw [Proof.PaperA_eq_A (by have : 2 ≤ l := hl; omega : 1 ≤ l)]⟩

section Limits

open Filter Topology

theorem paperExponent_mem_Icc : paperExponent ∈ Set.Icc (1 / 2) 1 := by
  rw [Proof.paperExponent_eq_dExp]
  exact ⟨half_le_dExp, dExp_le_one⟩

private theorem eventually_log_A_gt {a : ℝ} (ha : a < dExp) :
    ∀ᶠ m : ℕ in atTop, a < -Real.log (A m) / Real.log m := by
  let δ := (dExp - a) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C, hC, hbound⟩ := A_le_rpow_of_lt_dExp hδ
  have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun m : ℕ => Real.log C / Real.log m) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hlog
  have he := (tendsto_order.1 hconst).2 δ hδ
  filter_upwards [eventually_ge_atTop (2 : ℕ), he] with m hm hmδ
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by positivity
  have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have h := Real.log_le_log (A_pos hm1) (hbound m hm1)
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hm0 _).ne',
    Real.log_rpow hm0] at h
  rw [div_lt_iff₀ hlogm] at hmδ
  rw [lt_div_iff₀ hlogm]
  dsimp [δ] at *
  nlinarith

theorem PaperA_log_exponent :
    Tendsto (fun m : ℕ => -Real.log (PaperA m) / Real.log m) atTop (𝓝 paperExponent) := by
  rw [Proof.paperExponent_eq_dExp]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_log_A_gt ha] with m hm h
    rwa [Proof.PaperA_eq_A (by omega : 1 ≤ m)]
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    rw [Proof.PaperA_eq_A (by omega : 1 ≤ m)]
    exact (le_csSup dSet_bddAbove ⟨m, hm, rfl⟩).trans_lt hb

theorem PaperPsi_log_exponent :
    Tendsto (fun m : ℕ => -Real.log (PaperPsi m) / Real.log m) atTop (𝓝 paperExponent) := by
  rw [Proof.paperExponent_eq_dExp]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_log_A_gt ha] with m hm h
    rw [Proof.PaperPsi_eq_Dfun (by omega : 1 ≤ m)]
    have hlower := Dfun_lower (m := m) (by omega)
    have hDpos : 0 < Dfun m := lt_of_lt_of_le (by positivity) hlower
    have hlog := Real.log_le_log hDpos (Dfun_le_A (by omega : 1 ≤ m))
    have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    exact h.trans_le (div_le_div_of_nonneg_right (neg_le_neg hlog) hlogm.le)
  · have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hconst : Tendsto (fun m : ℕ =>
        (dExp * Real.log 2 + Real.log 8) / Real.log m) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds hlog
    have he := (tendsto_order.1 hconst).2 (b - dExp) (sub_pos.2 hb)
    filter_upwards [eventually_ge_atTop (2 : ℕ), he] with m hm hmb
    rw [Proof.PaperPsi_eq_Dfun (by omega : 1 ≤ m)]
    have hm0 : (0 : ℝ) < m := by positivity
    have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have h := Real.log_le_log (show 0 < ((2 * m : ℕ) : ℝ) ^ (-dExp) / 8 by positivity)
      (Dfun_lower (m := m) (by omega))
    rw [Real.log_div (by positivity : (((2 * m : ℕ) : ℝ) ^ (-dExp)) ≠ 0)
      (by norm_num), Real.log_rpow (by positivity)] at h
    push_cast at h
    rw [Real.log_mul (by norm_num) hm0.ne'] at h
    rw [div_lt_iff₀ hlogm] at hmb ⊢
    nlinarith

end Limits

private theorem exists_sample_system {N n : ℕ} (C : Sweep (Fin N))
    (k : ℕ) (hkN : k < N) (s : Fin n → ℝ) (hs : StrictMono s)
    (hgs : ∀ t, C.Generic (s t)) :
    ∃ T : TSys (Fin N) n, T.Valid ∧ T.Rat ∧ T.FixedRank ∧
      (∀ u v, T.act u v = (C.sampleActivity (univ.image s) k (s u) (s v) : ℝ) / N) ∧
      (∀ u v, T.dist u v = (((C.marked k (s u)) \ (C.marked k (s v))).card : ℝ) / N) := by
  classical
  have hθ : ∀ t : Fin n, ∃ θ : ℝ, ∀ a, θ < C.val a (s t) ↔ a ∈ C.marked k (s t) := by
    intro t
    have hcomp : (C.marked k (s t))ᶜ.Nonempty := by
      apply card_pos.1
      rw [card_compl, DFunAux.card_marked C (hgs t), Fintype.card_fin, min_eq_left hkN.le]
      omega
    refine ⟨(C.marked k (s t))ᶜ.sup' hcomp (fun a => C.val a (s t)), fun a => ?_⟩
    constructor
    · intro ha
      by_contra hc
      exact ha.not_ge (le_sup' (fun a => C.val a (s t)) (mem_compl.mpr hc))
    · intro ha
      rw [sup'_lt_iff]
      exact fun a' ha' => DFunAux.lt_of_not_marked C (mem_compl.1 ha') ha
  choose θ hθ using hθ
  let T : TSys (Fin N) n :=
    ⟨C.x, C.y, fun _ => 1 / (N : ℝ), s, θ⟩
  have hV : T.Valid := ⟨C.hx, hs, fun a => by dsimp [T]; positivity⟩
  have hRat : T.Rat := fun a => ⟨1 / (N : ℚ), by simp [T]⟩
  have hmk : ∀ t a, T.Mk t a ↔ a ∈ C.marked k (s t) := hθ
  have hMarked : ∀ t, T.markedSet t = C.marked k (s t) := by
    intro t
    ext a
    simp [TSys.markedSet, hmk]
  have hMass : ∀ U : Finset (Fin N), T.mass U = (U.card : ℝ) / N := by
    intro U
    simp [TSys.mass, T, div_eq_mul_inv]
  have hRank : T.FixedRank := by
    intro t t'
    rw [hMass, hMass, hMarked, hMarked, DFunAux.card_marked C (hgs t),
      DFunAux.card_marked C (hgs t')]
  have hActive : ∀ u v a, T.ActiveOn u v a ↔
      C.SampleActive (univ.image s) k (s u) (s v) a := by
    intro u v a
    constructor
    · rintro ⟨t, t', hut, htv, hut', ht'v, hmt, hmt'⟩
      exact ⟨s t, mem_image.2 ⟨t, mem_univ _, rfl⟩,
        s t', mem_image.2 ⟨t', mem_univ _, rfl⟩,
        hs.monotone hut, hs.monotone htv, hs.monotone hut', hs.monotone ht'v,
        (hmk t a).1 hmt, fun h => hmt' ((hmk t' a).2 h)⟩
    · rintro ⟨z, hz, z', hz', hut, htv, hut', ht'v, hmt, hmt'⟩
      obtain ⟨t, _, rfl⟩ := mem_image.1 hz
      obtain ⟨t', _, rfl⟩ := mem_image.1 hz'
      exact ⟨t, t', hs.le_iff_le.1 hut, hs.le_iff_le.1 htv, hs.le_iff_le.1 hut',
        hs.le_iff_le.1 ht'v, (hmk t a).2 hmt, fun h => hmt' ((hmk t' a).1 h)⟩
  have hAct : ∀ u v, T.act u v = (C.sampleActivity (univ.image s) k (s u) (s v) : ℝ) / N := by
    intro u v
    unfold TSys.act Sweep.sampleActivity
    rw [hMass, Finset.filter_congr (fun a _ => hActive u v a)]
  refine ⟨T, hV, hRat, hRank, hAct, ?_⟩
  intro u v
  unfold TSys.dist
  rw [hMass, hMarked, hMarked]

theorem paper_sweep_power_sum {q : ℝ} (hq : 1 / paperExponent < q) :
    ∃ Cq : ℝ, 0 < Cq ∧
      ∀ {N n l : ℕ} (C : Sweep (Fin N)), C.PaperGeneric →
      ∀ k : ℕ, 1 ≤ k → k < N →
      ∀ s : Fin n → ℝ, StrictMono s → (∀ t, C.Generic (s t)) →
      ∀ {i j : Fin n} (J : SIntervals n l), TSys.Inside J i j →
      ∑ t, ((C.sampleActivity (univ.image s) k (s (J.t₀ t)) (s (J.t₁ t)) : ℝ) / N) ^ q ≤
        Cq * ((C.sampleActivity (univ.image s) k (s i) (s j) : ℝ) / N) ^ q := by
  rw [Proof.paperExponent_eq_dExp] at hq
  obtain ⟨Cq, hCq, hsum⟩ := sum_act_rpow_le hq
  refine ⟨Cq, hCq, ?_⟩
  intro N n l C hgen k hk hkN s hs hgs i j J hJ
  obtain ⟨T, hV, hRat, hRank, hAct, _⟩ := exists_sample_system C k hkN s hs hgs
  have h := hsum T hV hRat hRank J hJ
  simpa only [hAct] using h

theorem Proof.paper_lemma2_2 {q : ℝ} (hq : 1 / paperExponent < q) :
    ∃ Cq : ℝ, 0 < Cq ∧
      ∀ {N n l : ℕ} (C : Sweep (Fin N)), C.PaperGeneric →
      ∀ k : ℕ, 1 ≤ k → k < N →
      ∀ s : Fin n → ℝ, StrictMono s → (∀ t, C.Generic (s t)) →
      ∀ {i j : Fin n} (J : SIntervals n l), i ≤ j → TSys.Inside J i j →
      ∀ bbar : ℝ, (∀ t, (C.sampleActivity (univ.image s) k (s (J.t₀ t)) (s (J.t₁ t)) : ℝ) / N ≤ bbar) →
      ∑ t, ((C.sampleActivity (univ.image s) k (s (J.t₀ t)) (s (J.t₁ t)) : ℝ) / N) ^ q ≤
        Cq * ((C.sampleActivity (univ.image s) k (s i) (s j) : ℝ) / N) *
          max (((C.marked k (s i) \ C.marked k (s j)).card : ℝ) / N) bbar ^ (q - 1) := by
  rw [Proof.paperExponent_eq_dExp] at hq
  obtain ⟨Cq, hCq, hsum⟩ := lemma2_2_shallow hq
  refine ⟨Cq, hCq, ?_⟩
  intro N n l C hgen k hk hkN s hs hgs i j J hij hJ bbar hb
  obtain ⟨T, hV, hRat, hRank, hAct, hDist⟩ := exists_sample_system C k hkN s hs hgs
  have h := hsum T hV hRat hRank J hij hJ bbar (fun t => (hAct _ _).trans_le (hb t))
  simpa only [hAct, hDist] using h

open Filter Topology in
theorem Proof.paper_lemma2_1 :
    ∃ d ∈ Set.Icc (1 / 2 : ℝ) 1,
      Tendsto (fun m : ℕ => -Real.log (PaperA m) / Real.log m) atTop (𝓝 d) ∧
      Tendsto (fun m : ℕ => -Real.log (PaperPsi m) / Real.log m) atTop (𝓝 d) ∧
      (∀ q : ℝ, 1 / d < q →
        ∃ Cq : ℝ, 0 < Cq ∧
          ∀ {N n l : ℕ} (C : Sweep (Fin N)), C.PaperGeneric →
          ∀ k : ℕ, 1 ≤ k → k < N →
          ∀ s : Fin n → ℝ, StrictMono s → (∀ t, C.Generic (s t)) →
          ∀ {i j : Fin n} (J : SIntervals n l), TSys.Inside J i j →
          ∑ t, ((C.sampleActivity (univ.image s) k (s (J.t₀ t)) (s (J.t₁ t)) : ℝ) / N) ^ q ≤
            Cq * ((C.sampleActivity (univ.image s) k (s i) (s j) : ℝ) / N) ^ q) :=
  ⟨paperExponent, paperExponent_mem_Icc, PaperA_log_exponent, PaperPsi_log_exponent,
    fun _ hq => paper_sweep_power_sum hq⟩

theorem Proof.paperExponent_eq_one : paperExponent = 1 :=
  Proof.paperExponent_eq_dExp.trans Proof.dExp_eq_one

end Halving
