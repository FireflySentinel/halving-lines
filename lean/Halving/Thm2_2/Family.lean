module

public import Halving.Thm2_2.Hyp
public import Halving.Prop6_2.VerticalInfo

/-!
# Proof of Theorem 2.2: the statements on the processes of the random choices and on the inputs `treeInput`

Proofs of the statements `RposStmt`, `PathsStmt`, `L55Stmt`, `NearStmt`,
`EvStmt` of `Halving/Thm2_2/Hyp.lean`.

* `rpos_holds`: the local mass `r(I, U) = M.F.r (ocHull I) U` of `treeInput` is positive when the slope
  of a flag lies in `I` and its point in `U` (`Process.flag_r_pos`).
* `paths_holds`: Lemma 5.2, (5.3) (`Lemma5_3.flag_R_paths_eq5_3`); on order-connected slope sets the
  local mass of `treeInput` is that of the flag setup (`TreeInput.treeInput_r_eq`).
* `l55_holds`: Lemma 5.5 on the history cells (`Lemma6_3.HypL55`) for `p = 1/d`.  The proof of
  `Lemma6_3.hypL55_of_flags` only uses the local mass on the slope intervals `Icell` of the end
  angle cells; `hypL55_of_flags_oc` is that proof with the hypothesis `π.r = F.r` replaced by
  equality on these intervals, which holds for `treeInput`.
* `near_holds`: the `𝒪`-leaves near a midline (the first exclusion in the proof of Lemma 6.3).
  On `𝒪` with `P` not far from the midlines, `(C - 1) D ≤ bMid` (`Lemma6_3.over_near_le_bMid`);
  `bMid` is at most the boundary term `Choices.bnd` with `κ = π.κ` (`bMid_le_bnd`: a level near a
  midline in the sense of `farB` is near a boundary in the sense of Lemma 2.6,
  `Choices.nearBdry_of_farB`); Lemma 2.6 for the chosen shifts (`Choices.bnd_total`) bounds the average.
* `ev_holds`: `Prop6_2.vInfo_eq_vl`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Thm2_2

/-! ## The local masses of the inputs `treeInput` -/

section TreeInputs

open Finset Process SlopeTree TreeInput

/-- On order-connected slope sets the local mass of a process on `treeInput` is that of the flag setup. -/
theorem r_A {M : TreeModel} {σ : SegPar} {π : Proc M.N M.Φ (ℕ × ℤ)} (hI : π.toInput = treeInput M σ)
    {I : Set ℝ} (hIc : I.OrdConnected) (U : Finset (Fin M.N)) : π.r I U = M.F.r I U := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  exact treeInput_r_eq (M := M) (σ := σ) hIc U

/-- The flags of a process on `treeInput` are flags of `M.F`. -/
theorem flags_A {M : TreeModel} {σ : SegPar} {π : Proc M.N M.Φ (ℕ × ℤ)}
    (hI : π.toInput = treeInput M σ) :
    ∀ g, ∃ f ∈ M.F.flags, π.P g = f.2 ∧ π.S g = M.F.flagSlope f := by
  intro g
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  exact ⟨g.1, g.2, rfl, rfl⟩

/-- **`RposStmt`**: the local masses of the inputs `treeInput` are positive on the flags. -/
theorem rpos_holds : RposStmt := by
  intro M σ π hI
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  intro g I U hS hP
  exact flag_r_pos M.F g.2 (subset_ocHull I hS) hP

/-- **`PathsStmt`**: the mark paths of Lemma 5.2 for the processes on the inputs `treeInput`. -/
theorem paths_holds : PathsStmt := by
  obtain ⟨C12, hC, h⟩ := Lemma5_3.flag_R_paths_eq5_3
  refine ⟨C12, hC, fun M σ π hI => ?_⟩
  obtain ⟨hx, hy, -⟩ := fields_A π hI
  rw [hx, hy]
  intro I hIc sI θ hθ U
  obtain ⟨κ, hκ, w, ch, h1, h2, h3, h4⟩ := h M.F I hIc sI θ hθ U
  refine ⟨κ, hκ, w, ch, h1, ?_, h3, ?_⟩
  · rw [r_A hI hIc]; exact h2
  · intro X Y hX hY
    rw [r_A hI hIc]
    exact h4 X Y hX hY

end TreeInputs

/-! ## Lemma 5.5 on the history cells -/

section L55

open Finset Process LowerBound Rectangles Lemma6_3

theorem hypL55_of_flags_oc {p : ℝ} (hp : 1 < p) (h4 : Lemma5_5.Hyp_eq2_1 p)
    (h5 : Lemma5_5.Hyp_lemma5_4 p) :
    ∃ c2 : ℝ, 0 < c2 ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ c3 : ℝ, 0 < c3 ∧ ∀ q : ℝ, p < q → q ≤ p + 1 →
    ∃ c5 : ℝ, 0 ≤ c5 ∧
    ∀ {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (π : Proc N Φ C)
      (F : Flags.FlagSetup N),
      π.Hyp → π.x = F.x → π.y = F.y → (∀ (c : C) (U : Finset (Fin N)), π.r (π.Icell c) U = F.r (π.Icell c) U) →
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
    rw [π.rr_three, π.rr_three1, hmemH.1 x.2, hr, hr]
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

end L55

section L55A

open Finset Process SlopeTree TreeInput

/-- **`L55Stmt`**: Lemma 5.5 on the history cells (`Lemma6_3.HypL55`) for the processes on the inputs
`treeInput`, `p = 1/d`. -/
theorem l55_holds : L55Stmt := by
  intro hd
  have hd0 : 0 < dExp := lt_of_lt_of_le (by norm_num) half_le_dExp
  have hp : 1 < 1 / dExp := by rw [lt_div_iff₀ hd0]; linarith
  obtain ⟨c2, hc2, hrest⟩ := hypL55_of_flags_oc hp (fun hq => sum_act_rpow_le hq)
    (fun hq => lemma5_4_shallow hq)
  refine ⟨c2, hc2, fun α hα hα1 => ?_⟩
  obtain ⟨c3, hc3, hrest⟩ := hrest α hα hα1
  refine ⟨c3, hc3, fun q hq hq1 => ?_⟩
  obtain ⟨c5, hc5, hrest⟩ := hrest q hq hq1
  refine ⟨c5, hc5, fun M σ π hI hH => ?_⟩
  obtain ⟨hx, hy, -⟩ := fields_A π hI
  exact hrest π M.F hH hx hy
    (fun c U => r_A hI (by unfold Proc.Icell; exact Set.ordConnected_Ico) U) (flags_A hI)

end L55A

/-! ## The `𝒪`-leaves near a midline -/

section Near

open Finset Process Choices

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-- **`bMid` is at most the boundary term of Lemma 2.6** with `κ = π.κ` (levels `j < Jt`), once the
leaf has depth `≤ Jt`: at a level counted in `bMid`, `P` is not far from the midlines of its cell
(`farB = false`), hence near a boundary in the sense of Lemma 2.6 (`nearBdry_of_farB`). -/
theorem bMid_le_bnd (π : Proc N Φ C) (hH : π.Hyp) {Jt : ℕ} (l : ℕ) (g : Φ)
    (hJt : Proc.leafDepth hH l g ≤ Jt) (hδ : 0 < π.δK) (hC : 0 ≤ π.Cc) :
    Lemma6_3.bMid hH l g ≤ bnd π π.κ Jt l g := by
  have hD : 0 ≤ π.Dsc l g := by unfold Proc.Dsc Proc.scale; exact (Rectangles.Dh_pos hδ _).le
  have hg := Proc.good_of_flag hH l g
  have hm := tree_mass_eq π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) hg
  have hnn : ∀ j, 0 ≤ Boundary.countedTrunc (σN π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g))
      π.Cc (π.Dsc l g) π.κ (gshift π l (π.hist l g))
      (zN π (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)) j := fun j =>
    countedTrunc_nonneg (σN_mono π _ _ _ _ _) (σN_nonneg π _ _ _ _ _) hC hD _ _ j
  unfold Lemma6_3.bMid Lemma6_3.splitInfo bnd Bterm
  refine le_trans (sum_le_sum fun j _ => ?_)
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hJt) fun j _ _ => hnn j)
  set T := Proc.treeOf hH l g
  set x := Proc.ptOf hH l g
  have hmj : ∀ i, T.mass i x = σN π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g)
      (Boundary.cell (gshift π l (π.hist l g)) i (zN π (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g))) :=
    fun i => hm i x
  by_cases hc : (2 : ℝ) ^ (-π.Dsc l g) ≤ T.mass j x ∧ Lemma6_3.NearMid π l g j
  · rw [if_pos hc]
    have hnear : Boundary.NearBdry π.κ (gshift π l (π.hist l g)) j
        (zN π (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)) :=
      nearBdry_of_farB π l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g) (π.rootW_pos hg)
        (π.rootH_pos hg) hc.2
    have hgs : gshift π l (π.hist l g) =
        nshift (π.J + 1) (svec ((π.θ l (π.hist l g)).1, (π.θ l (π.hist l g)).2.1)) := rfl
    unfold Boundary.countedTrunc
    rw [← hgs, ← hmj j, if_pos ⟨hc.1, hnear⟩]
    unfold Boundary.truncInfo
    rw [← hmj j, ← hmj (j + 1)]
    by_cases h0 : T.mass (j + 1) x = 0
    · rw [if_pos h0, h0, zero_div, Real.logb_zero, neg_zero]
      exact min_le_right _ _
    · rw [if_neg h0, ← Real.logb_inv, inv_div]
  · rw [if_neg hc]
    exact hnn j

/-- Pointwise: `(C - 1)` times the `D` of an `𝒪`-leaf near a midline is at most the boundary term of
the selected segment. -/
theorem over_near_le_bnd (π : Proc N Φ C) (hH : π.Hyp) {Jt : ℕ} (l : ℕ) (g : Φ)
    (hJt : Proc.leafDepth hH l g ≤ Jt) (hδ : 0 < π.δK) (hC : 1 ≤ π.Cc) :
    (π.Cc - 1) * (if Proc.Over hH l g ∧ ¬ Lemma6_3.farLab (π.recOf l g).lab then π.Dsc l g else 0)
      ≤ (if π.selected l g then bnd π π.κ Jt l g else 0) := by
  by_cases h : Proc.Over hH l g ∧ ¬ Lemma6_3.farLab (π.recOf l g).lab
  · rw [if_pos h, if_pos h.1.1]
    exact (Lemma6_3.over_near_le_bMid hH hδ.le hC l g h.1 h.2).trans
      (bMid_le_bnd π hH l g hJt hδ (by linarith))
  · rw [if_neg h, mul_zero]
    split_ifs
    · exact bnd_nonneg π _ _ _ _ hδ (by linarith)
    · exact le_rfl

/-- **`NearStmt`**: the `𝒪`-leaves near a midline, averaged over the random choice. -/
theorem near_holds : NearStmt := by
  intro N Φ _ C _ I Pa m κs Jt L _ hδ hR hC hJt i hκ hκ0 hκ1 n hn hH hdep
  have hC1 : 0 < Pa.Cc - 1 := by linarith
  have hκ0' : 0 < κs i := by rw [hκ]; exact hκ0
  have hκ1' : κs i ≤ 1 / 2 := by rw [hκ]; exact hκ1
  have htot := bnd_total I Pa κs Jt L hδ hR (by linarith) hJt i hκ0' hκ1' hn
  rw [hκ] at htot
  have hpt : ∀ ω, (Pa.Cc - 1) * (∑ g, (choiceFam I Pa κs Jt L ω).μ g *
        ∑ l ∈ range n, (if Proc.Over (hH ω) l g ∧
          ¬ Lemma6_3.farLab ((choiceFam I Pa κs Jt L ω).recOf l g).lab then
            (choiceFam I Pa κs Jt L ω).Dsc l g else 0)) ≤
      Packing.Ex (choiceFam I Pa κs Jt L ω) (fun g => ∑ l ∈ range n,
        if (choiceFam I Pa κs Jt L ω).selected l g then
          bnd (choiceFam I Pa κs Jt L ω) Pa.κ Jt l g else 0) := by
    intro ω
    unfold Packing.Ex
    rw [mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [mul_left_comm, mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_)
      ((choiceFam I Pa κs Jt L ω).μ_pos g).le
    exact over_near_le_bnd (choiceFam I Pa κs Jt L ω) (hH ω) l g (hdep ω l g) hδ hC.le
  have h1 := Packing.avg_mono (fun ω => wθ_nonneg hδ hR ω) hpt
  rw [Packing.avg_smul] at h1
  have h2 := h1.trans htot
  rw [div_mul_eq_mul_div, le_div_iff₀ hC1]
  linarith

end Near

/-! ## The vertical information -/

/-- **`EvStmt`**: the vertical information of `HorizInfo` is the `v_l` of the segment model. -/
theorem ev_holds : EvStmt := by
  intro N Φ _ C _ π l g
  exact Prop6_2.vInfo_eq_vl π l g

end Thm2_2
end Halving

end
