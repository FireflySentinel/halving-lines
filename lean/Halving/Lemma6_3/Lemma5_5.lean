module

public import Halving.Lemma6_3.Lemma5_5Flags
public import Halving.Lemma6_3.Defs

/-!
# Lemma 6.3: Lemma 5.5 on the history cells of the process

`hypL55_of_flags`: for the process `π : Process.Proc` built on a `Flags.FlagSetup` `F` (coordinates,
slopes and local mass of `F`, every flag of `π` a flag of `F`), the hypothesis
`Lemma6_3.HypL55 π q c₂ c₃ c₅ α` of Lemma 6.3 (Lemma 5.5, `lem:dispersed`, on every history cell, in
the native form of `eq6_8_seg`) holds, with `c₂` depending only on `p`, `c₃` only on `p, α`,
`c₅` only on `p, α, q`.  (2.1) and Lemma 5.4 enter as `Lemma5_5.Hyp_eq2_1 p`,
`Lemma5_5.Hyp_lemma5_4 p`; `hypL55_dExp` fills them with `sum_act_rpow_le`, `lemma5_4_shallow`
for `p = 1/dExp`, `dExp < 1`.

On the history cell of `g` after `l` segments, the law of Lemma 5.5 is the conditional law of the
flag (`condH`), the slope cells are the next end angle cells `Icell (cOf l ·)` (ordered by their
left ends), `I = Icell` of the current cell, `U = Usp` of the history; Lemma 5.5 is
`Lemma5_5Flags.lemma5_5_flags`.  Its entropy term is `∑ μ t_l` and its cost term is
`∑ μ log₂(rr(3l)/rr(3l+1))` (multiplied by the probability of the cell).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Lemma6_3

open Finset Process LowerBound Rectangles

/-- Sums over the subtype of a finite set, filtered. -/
theorem sum_sub_filter {Φ : Type} (H : Finset Φ) (P : Φ → Prop) [DecidablePred P] (f : Φ → ℝ) :
    ∑ x : {ω // ω ∈ H} with P x.1, f x.1 = ∑ ω ∈ H with P ω, f ω := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_coe_sort H (fun ω => if P ω then f ω else 0)

/-- Grouping a filtered sum of fibre sums. -/
theorem sum_fiber_filter {Ψ : Type} [Fintype Ψ] {n : ℕ} (cell : Ψ → Fin n) (ν : Ψ → ℝ)
    (P : Fin n → Prop) [DecidablePred P] :
    ∑ J ∈ univ.filter P, ∑ x with cell x = J, ν x = ∑ x with P (cell x), ν x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun x => P (cell x)))
    (t := univ.filter P) (g := cell) (fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩)]
  refine Finset.sum_congr rfl fun J hJ => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
  constructor
  · rintro rfl; exact ⟨hJ, rfl⟩
  · rintro ⟨-, h⟩; exact h

/-- **Lemma 5.5 on the history cells of the process built on a `FlagSetup`.** -/
theorem hypL55_of_flags {p : ℝ} (hp : 1 < p) (h4 : Lemma5_5.Hyp_eq2_1 p)
    (h5 : Lemma5_5.Hyp_lemma5_4 p) :
    ∃ c2 : ℝ, 0 < c2 ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ c3 : ℝ, 0 < c3 ∧ ∀ q : ℝ, p < q → q ≤ p + 1 →
    ∃ c5 : ℝ, 0 ≤ c5 ∧
    ∀ {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (π : Proc N Φ C)
      (F : Flags.FlagSetup N),
      π.Hyp → π.x = F.x → π.y = F.y → π.r = F.r →
      (∀ g, ∃ f ∈ F.flags, π.P g = f.2 ∧ π.S g = F.flagSlope f) →
      HypL55 π q c2 c3 c5 α := by
  obtain ⟨c2, hc2, hrest⟩ := Lemma5_5Flags.lemma5_5_flags hp h4 h5
  refine ⟨c2, hc2, fun α hα hα1 => ?_⟩
  obtain ⟨c3, hc3, hrest⟩ := hrest α hα hα1
  refine ⟨c3, hc3, fun q hpq hq1 => ?_⟩
  obtain ⟨K, hK⟩ := hrest q hpq hq1
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro N Φ _ C _ π F hH hx hy hr hfl
  unfold HypL55
  intro l g u0 hu0 hμg x0 y0 Fs hD h57
  -- the history cell
  have hmemH : ∀ {ω : Φ}, ω ∈ hAt π.model l g ↔ π.hist l ω = π.hist l g := fun {ω} => by
    rw [mem_hAt]
    exact π.obs3_eq l ω g
  have ham : 0 < π.model.toFilt.am (3 * l) g := π.model.toFilt.am_pos (3 * l) hμg
  have hsumH : ∑ ω ∈ hAt π.model l g, π.μ ω = π.model.toFilt.am (3 * l) g := rfl
  -- the flags of `F`
  choose fl hflm hflP hflS using hfl
  -- the next end angle cells, ordered by their left ends
  let cs : Finset C := (hAt π.model l g).image (π.cOf l)
  have hIco : ∀ (c : C) (s : ℝ), s ∈ π.Icell c ↔ π.sc c ≤ s ∧ s < π.sc c + π.wc c :=
    fun c s => Iff.rfl
  have hdis : ∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' → Disjoint (π.Icell c) (π.Icell c') := by
    intro c hc c' hc' hne
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨ω', -, rfl⟩ := Finset.mem_image.1 hc'
    exact hH.cell_disj (l + 1) ω ω' hne
  have hsc_mem : ∀ c, π.sc c ∈ π.Icell c := fun c =>
    (hIco c _).2 ⟨le_rfl, by linarith [hH.wc_pos c]⟩
  have hscinj : ∀ c ∈ cs, ∀ c' ∈ cs, π.sc c = π.sc c' → c = c' := by
    intro c hc c' hc' he
    by_contra hne
    exact Set.disjoint_left.1 (hdis c hc c' hc' hne) (hsc_mem c) (he ▸ hsc_mem c')
  have hscord : ∀ c ∈ cs, ∀ c' ∈ cs, π.sc c < π.sc c' →
      ∀ s ∈ π.Icell c, ∀ s' ∈ π.Icell c', s < s' := by
    intro c hc c' hc' hlt s hs s' hs'
    have hne : c ≠ c' := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hle : π.sc c + π.wc c ≤ π.sc c' := by
      by_contra h
      push Not at h
      exact Set.disjoint_left.1 (hdis c hc c' hc' hne) ((hIco c _).2 ⟨hlt.le, h⟩) (hsc_mem c')
    rw [hIco] at hs hs'
    linarith [hs.2, hs'.1]
  let ks : Finset ℝ := cs.image π.sc
  let eo : Fin ks.card ≃o {x // x ∈ ks} := ks.orderIsoOfFin rfl
  have hks : ∀ ω ∈ hAt π.model l g, π.sc (π.cOf l ω) ∈ ks := fun ω hω =>
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hω)
  let Φ' := {ω // ω ∈ hAt π.model l g}
  let cell : Φ' → Fin ks.card := fun x => eo.symm ⟨π.sc (π.cOf l x.1), hks x.1 x.2⟩
  have hcJ : ∀ J : Fin ks.card, ∃ c ∈ cs, π.sc c = (eo J : ℝ) := fun J =>
    Finset.mem_image.1 (eo J).2
  choose cJ hcJm hcJs using hcJ
  let Jc : Fin ks.card → Set ℝ := fun J => π.Icell (cJ J)
  have hcell_c : ∀ x : Φ', cJ (cell x) = π.cOf l x.1 := by
    intro x
    apply hscinj _ (hcJm _) _ (Finset.mem_image_of_mem _ x.2)
    rw [hcJs]
    show ((eo (eo.symm ⟨π.sc (π.cOf l x.1), hks x.1 x.2⟩) : {x // x ∈ ks}) : ℝ) = _
    rw [OrderIso.apply_symm_apply]
  have hcell_iff : ∀ x y : Φ', cell y = cell x ↔ π.cOf l y.1 = π.cOf l x.1 := by
    intro x y
    constructor
    · intro h
      rw [← hcell_c x, ← hcell_c y, h]
    · intro h
      show eo.symm ⟨π.sc (π.cOf l y.1), hks y.1 y.2⟩ = eo.symm ⟨π.sc (π.cOf l x.1), hks x.1 x.2⟩
      congr 1
      exact Subtype.ext (show π.sc (π.cOf l y.1) = π.sc (π.cOf l x.1) by rw [h])
  have hord : ∀ J J' : Fin ks.card, J < J' → ∀ s ∈ Jc J, ∀ s' ∈ Jc J', s < s' := by
    intro J J' h
    have h1 : (eo J : ℝ) < eo J' := Subtype.coe_lt_coe.2 (eo.strictMono h)
    rw [← hcJs J, ← hcJs J'] at h1
    exact hscord _ (hcJm J) _ (hcJm J') h1
  have hJI : ∀ J, Jc J ⊆ π.Icell (π.hist l g).1 := by
    intro J
    obtain ⟨ω, hω, hc⟩ := Finset.mem_image.1 (hcJm J)
    show π.Icell (cJ J) ⊆ _
    rw [← hc, ← hmemH.1 hω]
    exact hH.cell_nest l ω
  have hcellJ : ∀ J, ∃ x : Φ', cell x = J := by
    intro J
    obtain ⟨ω, hω, hc⟩ := Finset.mem_image.1 (hcJm J)
    refine ⟨⟨ω, hω⟩, ?_⟩
    show eo.symm ⟨π.sc (π.cOf l ω), hks ω hω⟩ = J
    rw [OrderIso.symm_apply_eq]
    apply Subtype.ext
    show π.sc (π.cOf l ω) = (eo J : ℝ)
    rw [hc, hcJs]
  have hflJ : ∀ x : Φ', F.flagSlope (fl x.1) ∈ Jc (cell x) := by
    intro x
    show F.flagSlope (fl x.1) ∈ π.Icell (cJ (cell x))
    rw [hcell_c, ← hflS]
    exact hH.mem_cell (l + 1) x.1
  have hflU : ∀ x : Φ', (fl x.1).2 ∈ Usp (π.hist l g).2 := by
    intro x
    rw [← hflP, ← hmemH.1 x.2]
    exact (Proc.hist_props hH l x.1).2.1
  -- the conditional law
  let ν : Φ' → ℝ := fun x => π.μ x.1 / π.model.toFilt.am (3 * l) g
  have hν0 : ∀ x, 0 ≤ ν x := fun x => div_nonneg (π.μ_pos x.1).le ham.le
  have hν1 : ∑ x, ν x = 1 := by
    show ∑ x : Φ', π.μ x.1 / π.model.toFilt.am (3 * l) g = 1
    rw [Finset.sum_coe_sort (hAt π.model l g) (fun ω => π.μ ω / π.model.toFilt.am (3 * l) g),
      ← Finset.sum_div, hsumH, div_self ham.ne']
  have hcondQ : ∀ (Q : Φ → Prop) [DecidablePred Q], ∑ ω ∈ Fs with Q ω, condH π l g ω =
      ∑ ω ∈ hAt π.model l g with (ω ∈ Fs ∧ Q ω), π.μ ω / π.model.toFilt.am (3 * l) g := by
    intro Q _
    unfold condH
    rw [Finset.sum_ite_mem]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [Finset.mem_inter, Finset.mem_filter]
    tauto
  have hz_eq : ∀ ω, Yof π x0 y0 ω = F.aS (fl ω) - F.flagSlope (fl ω) * x0 + y0 := by
    intro ω
    unfold Yof Flags.FlagSetup.aS
    rw [hflS ω, hflP ω, hx, hy]
  obtain ⟨hDz, hDα, hDb⟩ := hD
  let Fs' : Finset Φ' := univ.filter (fun x => x.1 ∈ Fs)
  have hz' : ∀ x ∈ Fs', F.aS (fl x.1) - F.flagSlope (fl x.1) * x0 + y0 ≠ 0 := by
    intro x hx'
    rw [← hz_eq]
    exact hDz x.1 (Finset.mem_filter.1 hx').2
  have hα' : α ≤ ∑ x ∈ Fs', ν x := by
    have e1 := hcondQ (fun _ => True)
    have e2 := sum_sub_filter (hAt π.model l g) (fun ω => ω ∈ Fs ∧ True)
      (fun ω => π.μ ω / π.model.toFilt.am (3 * l) g)
    have e3 : ∑ ω ∈ Fs with True, condH π l g ω = ∑ ω ∈ Fs, condH π l g ω := by
      rw [Finset.filter_true_of_mem (fun _ _ => trivial)]
    have e4 : ∑ x ∈ Fs', ν x = ∑ x : Φ' with (x.1 ∈ Fs ∧ True), ν x := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fs']
    rw [e4]
    calc α ≤ ∑ ω ∈ Fs, condH π l g ω := hDα
      _ = _ := e3.symm
      _ = _ := e1
      _ = _ := e2.symm
  have hband' : ∀ (pos : Bool) (i : ℤ), ∑ x ∈ Fs' with
      SBand pos i (F.aS (fl x.1) - F.flagSlope (fl x.1) * x0 + y0), ν x ≤ (2 : ℝ) ^ (-u0) := by
    intro pos i
    have e1 := hcondQ (fun ω => SBand pos i (Yof π x0 y0 ω))
    have e2 := sum_sub_filter (hAt π.model l g) (fun ω => ω ∈ Fs ∧ SBand pos i (Yof π x0 y0 ω))
      (fun ω => π.μ ω / π.model.toFilt.am (3 * l) g)
    have e4 : ∑ x ∈ Fs' with SBand pos i (F.aS (fl x.1) - F.flagSlope (fl x.1) * x0 + y0), ν x =
        ∑ x : Φ' with (x.1 ∈ Fs ∧ SBand pos i (Yof π x0 y0 x.1)), ν x := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fs', hz_eq]
    rw [e4]
    calc _ = _ := e2
      _ = _ := e1.symm
      _ ≤ _ := hDb pos i
  -- the conditional probabilities of the cells
  have ham_x : ∀ x : Φ', π.model.toFilt.am (3 * l) x.1 = π.model.toFilt.am (3 * l) g := by
    intro x
    exact π.model.toFilt.am_congr (3 * l) ((mem_hAt π.model).1 x.2)
  have ham1 : ∀ x : Φ', π.model.toFilt.am (3 * l + 1) x.1 =
      ∑ ω ∈ hAt π.model l g with π.cOf l ω = π.cOf l x.1, π.μ ω := by
    intro x
    unfold Filt.am atomMass massOf
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    rw [Finset.mem_filter, Finset.mem_filter, hmemH]
    simp only [Finset.mem_univ, true_and]
    rw [show π.model.obs (3 * l + 1) ω = π.model.obs (3 * l + 1) x.1 ↔
      π.hist l ω = π.hist l x.1 ∧ π.cOf l ω = π.cOf l x.1 from π.obs31_eq l ω x.1, hmemH.1 x.2]
  have hprc : ∀ x : Φ', ∑ y with cell y = cell x, ν y = π.model.toFilt.cond (3 * l) x.1 := by
    intro x
    have e1 : ∑ y with cell y = cell x, ν y = ∑ y : Φ' with π.cOf l y.1 = π.cOf l x.1, ν y :=
      Finset.sum_congr (Finset.filter_congr fun y _ => hcell_iff x y) fun _ _ => rfl
    have e2 := sum_sub_filter (hAt π.model l g) (fun ω => π.cOf l ω = π.cOf l x.1)
      (fun ω => π.μ ω / π.model.toFilt.am (3 * l) g)
    rw [e1]
    refine e2.trans ?_
    unfold Filt.cond
    rw [ham_x, ham1, Finset.sum_div]
  -- (5.7)
  have h57' : ∑ J ∈ univ.filter (fun J => (2 : ℝ) ^ (-(c2 * u0)) < ∑ x with cell x = J, ν x),
      (∑ x with cell x = J, ν x) ≤ α / 4 := by
    rw [sum_fiber_filter cell ν (fun J => (2 : ℝ) ^ (-(c2 * u0)) < ∑ x with cell x = J, ν x)]
    have e1 : ∑ x with (2 : ℝ) ^ (-(c2 * u0)) < ∑ y with cell y = cell x, ν y, ν x =
        ∑ x : Φ' with (2 : ℝ) ^ (-(c2 * u0)) < π.model.toFilt.cond (3 * l) x.1, ν x :=
      Finset.sum_congr (Finset.filter_congr fun x _ => by rw [hprc x]) fun _ _ => rfl
    have e2 := sum_sub_filter (hAt π.model l g)
      (fun ω => (2 : ℝ) ^ (-(c2 * u0)) < π.model.toFilt.cond (3 * l) ω)
      (fun ω => π.μ ω / π.model.toFilt.am (3 * l) g)
    rw [e1]
    refine (e2.trans (Finset.sum_div _ _ _).symm).le.trans ?_
    rw [div_le_iff₀ ham]
    exact h57
  -- Lemma 5.5
  have key := hK u0 hu0 F (π.Icell (π.hist l g).1) (Usp (π.hist l g).2) Jc ν (fun x => fl x.1)
    cell Fs' x0 y0 (by unfold Proc.Icell; exact Set.ordConnected_Ico)
    (fun J => by show (π.Icell (cJ J)).OrdConnected; unfold Proc.Icell; exact Set.ordConnected_Ico)
    hJI hord (fun x => hflm x.1) hflJ hflU hcellJ hν0 hν1 hz' hα' hband' h57'
  -- back to the flags of the cell
  have hfib : ∀ h : Fin ks.card → ℝ,
      ∑ J, (∑ x with cell x = J, ν x) * h J = ∑ x, ν x * h (cell x) := by
    intro h
    rw [← Finset.sum_fiberwise univ cell (fun x => ν x * h (cell x))]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
  have hlhs : ∑ J, (∑ x with cell x = J, ν x) * (-Real.logb 2 (∑ x with cell x = J, ν x)) =
      ∑ x : Φ', ν x * π.model.tl l x.1 := by
    rw [hfib (fun J => -Real.logb 2 (∑ x with cell x = J, ν x))]
    refine Finset.sum_congr rfl fun x _ => ?_
    show ν x * -Real.logb 2 (∑ y with cell y = cell x, ν y) =
      ν x * -Real.logb 2 (π.model.toFilt.cond (3 * l) x.1)
    rw [hprc x]
  have hrhs : ∑ J, (∑ x with cell x = J, ν x) *
      Real.logb 2 (F.r (π.Icell (π.hist l g).1) (Usp (π.hist l g).2) /
        F.r (Jc J) (Usp (π.hist l g).2)) =
      ∑ x : Φ', ν x * Real.logb 2 (π.rr (3 * l) x.1 / π.rr (3 * l + 1) x.1) := by
    rw [hfib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [π.rr_three, π.rr_three1, hmemH.1 x.2, hr]
    show ν x * Real.logb 2 (F.r (π.Icell (π.hist l g).1) (Usp (π.hist l g).2) /
        F.r (π.Icell (cJ (cell x))) (Usp (π.hist l g).2)) = _
    rw [hcell_c]
  rw [hlhs, hrhs] at key
  -- multiply by the probability of the cell
  have hmul : ∀ X : Φ → ℝ, ∑ ω ∈ hAt π.model l g, π.model.μ ω * X ω =
      π.model.toFilt.am (3 * l) g * ∑ x : Φ', ν x * X x.1 := by
    intro X
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (hAt π.model l g)]
    refine Finset.sum_congr rfl fun x _ => ?_
    show π.μ x.1 * X x.1 = π.model.toFilt.am (3 * l) g * (π.μ x.1 / π.model.toFilt.am (3 * l) g * X x.1)
    field_simp
  rw [hmul (fun ω => π.model.tl l ω),
    hmul (fun ω => Real.logb 2 (π.rr (3 * l) ω / π.rr (3 * l + 1) ω))]
  have hK' : c3 * u0 - max K 0 ≤ c3 * u0 - K := by linarith [le_max_left K 0]
  have h1 := mul_le_mul_of_nonneg_left key ham.le
  have h2 := mul_le_mul_of_nonneg_left hK' ham.le
  nlinarith

/-- **`HypL55` for `p = 1/dExp`** (`dExp < 1`): (2.1) and Lemma 5.4 from `sum_act_rpow_le` and
`lemma5_4_shallow`. -/
theorem hypL55_dExp (hd : dExp < 1) :
    ∃ c2 : ℝ, 0 < c2 ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ c3 : ℝ, 0 < c3 ∧
    ∀ q : ℝ, 1 / dExp < q → q ≤ 1 / dExp + 1 → ∃ c5 : ℝ, 0 ≤ c5 ∧
    ∀ {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (π : Proc N Φ C)
      (F : Flags.FlagSetup N),
      π.Hyp → π.x = F.x → π.y = F.y → π.r = F.r →
      (∀ g, ∃ f ∈ F.flags, π.P g = f.2 ∧ π.S g = F.flagSlope f) →
      HypL55 π q c2 c3 c5 α := by
  have hd0 : 0 < dExp := lt_of_lt_of_le (by norm_num) half_le_dExp
  have hp : 1 < 1 / dExp := by rw [lt_div_iff₀ hd0]; linarith
  exact hypL55_of_flags hp (fun hq => sum_act_rpow_le hq) (fun hq => lemma5_4_shallow hq)

end Lemma6_3
end Halving

end
