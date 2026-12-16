module

public import Halving.Core.Critical
public import Halving.Forks.Bands

/-!
# `SlopeTree.GeomHyp`: Lemma 4.1 for rank-`R` systems of a sweep at given slopes

For a sweep `C` (generic at the slopes used), a rank `R`, a point mass `w` and a finite set `E`
of state indices with increasing slopes `σ e`, the threshold system whose state `e` marks the
rank-`R` set `C.marked R (σ e)` has fixed rank; by Lemma 4.1 (`lemma4_1_sparse`, first case: band
multiplicity of `σ e - s₀`), the distances across any family of consecutive pairs of `E` sum to at
most `C_{ξ,b₁} |E|^ξ` times the total mass (`rk_bound`).
-/

@[expose] public section

namespace Halving.SlopeTreeGeom

open Finset
open Halving.Forks

/-- The constant of Lemma 4.1 (`lemma4_1_sparse`); `0` for `ξ ≤ 0`. -/
noncomputable def CL_lemma4_1 (ξ : ℝ) (b : ℕ) : ℝ :=
  if h : 0 < ξ then Classical.choose (lemma4_1_sparse h b) else 0

theorem CL_lemma4_1_nonneg (ξ : ℝ) (b : ℕ) : 0 ≤ CL_lemma4_1 ξ b := by
  unfold CL_lemma4_1
  split_ifs with h
  · exact (Classical.choose_spec (lemma4_1_sparse h b)).1.le
  · exact le_rfl

theorem CL_lemma4_1_spec {ξ : ℝ} (h : 0 < ξ) (b : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (T : TSys ι n) (hv : T.Valid) (hr : T.FixedRank) (s₀ : ℝ)
    (hB : BandMult (fun t => T.s t - s₀) b) :
    T.adjDistSum ≤ CL_lemma4_1 ξ b * (n : ℝ) ^ ξ * T.mass univ := by
  have e : CL_lemma4_1 ξ b = Classical.choose (lemma4_1_sparse h b) := dif_pos h
  rw [e]
  exact (Classical.choose_spec (lemma4_1_sparse h b)).2 T hv hr s₀ 0 0 (Or.inl hB)

section Thr

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Sweep ι)

/-- A threshold cutting out the rank-`R` marked set at slope `s`. -/
noncomputable def thrOf (R : ℕ) (s : ℝ) : ℝ :=
  if h : (univ.filter fun i => i ∉ C.marked R s).Nonempty then
    (univ.filter fun i => i ∉ C.marked R s).sup' h (fun i => C.val i s)
  else if h' : (univ : Finset ι).Nonempty then univ.inf' h' (fun i => C.val i s) - 1 else 0

theorem thrOf_spec (R : ℕ) (s : ℝ) (i : ι) : thrOf C R s < C.val i s ↔ i ∈ C.marked R s := by
  unfold thrOf
  split_ifs with h h'
  · constructor
    · intro hlt
      by_contra hni
      have hm : i ∈ univ.filter (fun i => i ∉ C.marked R s) := mem_filter.2 ⟨mem_univ i, hni⟩
      have := Finset.le_sup' (fun j => C.val j s) hm
      linarith
    · intro hi
      rw [Finset.sup'_lt_iff]
      intro j hj
      exact DFunAux.lt_of_not_marked C (mem_filter.1 hj).2 hi
  · constructor
    · intro _
      by_contra hni
      have hm : i ∈ univ.filter (fun i => i ∉ C.marked R s) := mem_filter.2 ⟨mem_univ i, hni⟩
      exact h ⟨i, hm⟩
    · intro _
      have := Finset.inf'_le (fun j => C.val j s) (mem_univ i)
      linarith
  · exact absurd ⟨i, mem_univ i⟩ h'

/-- The rank-`R` threshold system of `C` at the slopes `sl`, all points of mass `w`. -/
noncomputable def rkSys (R : ℕ) (w : ℝ) {n : ℕ} (sl : Fin n → ℝ) : TSys ι n where
  x := C.x
  y := C.y
  μ := fun _ => w
  s := sl
  a := fun k => thrOf C R (sl k)

theorem rkSys_Mk (R : ℕ) (w : ℝ) {n : ℕ} (sl : Fin n → ℝ) (k : Fin n) (i : ι) :
    (rkSys C R w sl).Mk k i ↔ i ∈ C.marked R (sl k) :=
  thrOf_spec C R (sl k) i

theorem rkSys_markedSet (R : ℕ) (w : ℝ) {n : ℕ} (sl : Fin n → ℝ) (k : Fin n) :
    (rkSys C R w sl).markedSet k = C.marked R (sl k) := by
  classical
  ext i
  simp only [TSys.markedSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact rkSys_Mk C R w sl k i

theorem rkSys_mass (R : ℕ) (w : ℝ) {n : ℕ} (sl : Fin n → ℝ) (U : Finset ι) :
    (rkSys C R w sl).mass U = w * U.card := by
  show ∑ i ∈ U, w = w * U.card
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end Thr

open Classical in
/-- **Lemma 4.1 for rank systems.**  Distances across consecutive pairs `(a k, b k)` of `E`. -/
theorem rk_bound {ξ : ℝ} (hξ : 0 < ξ) (b1 : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Sweep ι) (R : ℕ) {w : ℝ} (hw : 0 ≤ w) (σ : ℕ → ℝ) (E : Finset ℕ)
    (hσ : ∀ e ∈ E, ∀ e' ∈ E, e < e' → σ e < σ e')
    (hgen : ∀ e ∈ E, C.Generic (σ e)) (s₀ : ℝ) (hne : ∀ e ∈ E, σ e ≠ s₀)
    (hband : ∀ (pos : Bool) (i : ℤ), (E.filter fun e => inBand s₀ pos i (σ e)).card ≤ b1)
    {κ : Type*} (K : Finset κ) (a b : κ → ℕ) (ha : ∀ k ∈ K, a k ∈ E) (hb : ∀ k ∈ K, b k ∈ E)
    (hab : ∀ k ∈ K, a k < b k) (hcons : ∀ k ∈ K, ∀ e ∈ E, ¬ (a k < e ∧ e < b k))
    (hinj : ∀ k ∈ K, ∀ k' ∈ K, a k = a k' → k = k') :
    ∑ k ∈ K, w * ((C.marked R (σ (a k)) \ C.marked R (σ (b k))).card : ℝ) ≤
      CL_lemma4_1 ξ b1 * (E.card : ℝ) ^ ξ * (w * Fintype.card ι) := by
  classical
  have hRHS : 0 ≤ CL_lemma4_1 ξ b1 * (E.card : ℝ) ^ ξ * (w * Fintype.card ι) := by
    have := CL_lemma4_1_nonneg ξ b1
    positivity
  rcases K.eq_empty_or_nonempty with hK | ⟨k0, hk0⟩
  · rw [hK, Finset.sum_empty]
    exact hRHS
  set e := E.orderEmbOfFin rfl with he
  have hmemE : ∀ t, e t ∈ E := fun t => Finset.orderEmbOfFin_mem E rfl t
  have hrange : ∀ x ∈ E, ∃ t, e t = x := by
    intro x hx
    have : x ∈ Set.range e := by
      rw [he, Finset.range_orderEmbOfFin]
      exact hx
    exact this
  have hnpos : 0 < E.card := Finset.card_pos.2 ⟨a k0, ha k0 hk0⟩
  set sl : Fin E.card → ℝ := fun t => σ (e t) with hsl
  set T := rkSys C R w sl with hT
  have hv : T.Valid :=
    { hx := C.hx
      hs := fun t t' htt => hσ _ (hmemE t) _ (hmemE t') (e.strictMono htt)
      hμ := fun _ => hw }
  have hfr : T.FixedRank := by
    intro t t'
    rw [hT, rkSys_markedSet, rkSys_markedSet, rkSys_mass, rkSys_mass,
      DFunAux.card_marked C (hgen _ (hmemE t)), DFunAux.card_marked C (hgen _ (hmemE t'))]
  have hB : BandMult (fun t => T.s t - s₀) b1 := by
    refine ⟨fun t => sub_ne_zero.2 (hne _ (hmemE t)), fun pos i => ?_⟩
    refine le_trans ?_ (hband pos i)
    rw [← Finset.card_map e.toEmbedding]
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [mem_filter] at ht ⊢
    obtain ⟨-, h1, h2, h3⟩ := ht
    have hne' : σ (e t) - s₀ ≠ 0 := sub_ne_zero.2 (hne _ (hmemE t))
    refine ⟨hmemE t, ?_, h2, h3⟩
    show if pos then 0 < σ (e t) - s₀ else σ (e t) - s₀ < 0
    cases pos
    · simp only [Bool.false_eq_true, iff_false, not_lt] at h1
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact lt_of_le_of_ne h1 hne'
    · simp only [↓reduceIte]
      exact h1.2 rfl
  have hL := CL_lemma4_1_spec hξ b1 T hv hfr s₀ hB
  rw [hT, rkSys_mass] at hL
  rw [Finset.card_univ] at hL
  -- the index of a k
  let idx : κ → Fin E.card := fun k =>
    if h : ∃ t, e t = a k then h.choose else ⟨0, hnpos⟩
  have hidx : ∀ k ∈ K, e (idx k) = a k := by
    intro k hk
    have h : ∃ t, e t = a k := hrange _ (ha k hk)
    simp only [idx, dif_pos h]
    exact h.choose_spec
  have hsucc : ∀ k ∈ K, ∃ h : (idx k).val + 1 < E.card, e ⟨(idx k).val + 1, h⟩ = b k := by
    intro k hk
    obtain ⟨t', ht'⟩ := hrange _ (hb k hk)
    have hlt : idx k < t' := by
      rw [← e.lt_iff_lt, hidx k hk, ht']
      exact hab k hk
    have heq : t'.val = (idx k).val + 1 := by
      by_contra hne'
      have h1 : (idx k).val + 1 < t'.val := by
        have := Fin.lt_def.1 hlt
        omega
      have h2 : (idx k).val + 1 < E.card := lt_trans h1 t'.isLt
      have c1 : e (idx k) < e ⟨(idx k).val + 1, h2⟩ := e.strictMono (Fin.lt_def.2 (by simp))
      have c2 : e ⟨(idx k).val + 1, h2⟩ < e t' := e.strictMono (Fin.lt_def.2 (by simpa using h1))
      rw [hidx k hk] at c1
      rw [ht'] at c2
      exact hcons k hk _ (hmemE _) ⟨c1, c2⟩
    have h2 : (idx k).val + 1 < E.card := by rw [← heq]; exact t'.isLt
    refine ⟨h2, ?_⟩
    rw [← ht']
    congr 1
    exact Fin.ext heq.symm
  set g : Fin E.card → ℝ := fun t => if h : t.val + 1 < E.card then T.dist t ⟨t.val + 1, h⟩ else 0
    with hg
  have hg0 : ∀ t, 0 ≤ g t := by
    intro t
    simp only [hg]
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => hw
    · exact le_rfl
  have hadj : T.adjDistSum = ∑ t, g t := rfl
  have hterm : ∀ k ∈ K, w * ((C.marked R (σ (a k)) \ C.marked R (σ (b k))).card : ℝ) =
      g (idx k) := by
    intro k hk
    obtain ⟨h2, hb'⟩ := hsucc k hk
    simp only [hg, dif_pos h2]
    unfold TSys.dist
    rw [hT, rkSys_markedSet, rkSys_markedSet, rkSys_mass]
    simp only [hsl, hb', hidx k hk]
  have hidx_inj : Set.InjOn idx K := by
    intro k hk k' hk' h
    apply hinj k hk k' hk'
    rw [← hidx k hk, ← hidx k' hk', h]
  calc ∑ k ∈ K, w * ((C.marked R (σ (a k)) \ C.marked R (σ (b k))).card : ℝ)
      = ∑ k ∈ K, g (idx k) := Finset.sum_congr rfl hterm
    _ = ∑ t ∈ K.image idx, g t := (Finset.sum_image hidx_inj).symm
    _ ≤ ∑ t, g t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun t _ _ => hg0 t)
    _ = T.adjDistSum := hadj.symm
    _ ≤ _ := by
      have : (Fintype.card ι : ℝ) * w = w * Fintype.card ι := by ring
      calc T.adjDistSum ≤ CL_lemma4_1 ξ b1 * (E.card : ℝ) ^ ξ * (w * (Fintype.card ι : ℕ)) := hL
        _ = _ := rfl

end Halving.SlopeTreeGeom
