module

public import Halving.Process

/-!
# The process of §6.1: the hypotheses of `rdata` for the local mass of a flag setup

For a `Flags.FlagSetup` `F`, the local mass `F.r` satisfies (5.1) (`R_eq5_1`, from `Flags.lemma5_1_eq5_1`
under `Flags.Prop_eq2_1`), (5.4) (`R_eq5_4`, `Marks.Chain.chains_eq5_4`), the consequence of (5.3) used for
the extra refinement (`R_eq5_3`, `Marks.Chain.chains_eq5_3`), positivity at flags and `r ≤ 1` for all
points.  With a `Proc` whose points, coordinates and local mass are those of `F` and whose flags
are flags of `F`, these give all hypotheses of `Proc.rdata` except `Proc.Hyp`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Classical

namespace Halving
namespace Process

open Finset Flags

/-- (5.1) for `F.r`, with a positive constant uniform in `N` and `F`. -/
theorem flag_R_eq5_1 {p : ℝ} (hp : 1 ≤ p) (h4 : Prop_eq2_1 p) {q : ℝ} (hq : p < q) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ {N : ℕ} (F : FlagSetup N), R_eq5_1 F.r q Cq := by
  obtain ⟨C, hC0, hC⟩ := lemma5_1_eq5_1 hp h4 hq
  refine ⟨C + 1, by linarith, ?_⟩
  intro N F U I hI ι _ J hJ hJI hdisj
  have h1 := hC F U I hI ι J hJ hJI hdisj
  have h0 : 0 ≤ F.r I U ^ q := Real.rpow_nonneg (FlagSetup.r_nonneg F I U) q
  nlinarith

/-- (5.4) for `F.r`. -/
theorem flag_R_eq5_4 : ∃ Cv : ℝ, 0 < Cv ∧ ∀ {N : ℕ} (F : FlagSetup N), R_eq5_4 F.x F.y F.r Cv := by
  obtain ⟨C', hC', h⟩ := Marks.Chain.chains_eq5_4
  exact ⟨C', hC', fun {N} F => h N F⟩

/-- `r(I, U ∩ Q) ≤ C₈ r(I, U)` for sheared rectangles `Q`, from (5.3). -/
theorem flag_R_eq5_3 : ∃ C8 : ℝ, 0 < C8 ∧ ∀ {N : ℕ} (F : FlagSetup N), R_eq5_3 F.x F.y F.r C8 := by
  obtain ⟨C, hC, h⟩ := Marks.Chain.chains_eq5_3
  refine ⟨C * C, mul_pos hC hC, ?_⟩
  intro N F I hI sI θ hθ U X Y hX hY
  obtain ⟨κ, hκ, w, ch, hw0, hwsum, -, -, hcov⟩ := h N F I hI sI θ hθ U
  refine (hcov X Y hX hY).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun k _ => ?_) hwsum) hC.le
  split_ifs
  · exact le_rfl
  · exact hw0 k

/-- The local mass of §5 is positive at a flag: `P ∈ A_I ∩ U` when the slope of the flag lies in `I`. -/
theorem flag_r_pos {N : ℕ} (F : FlagSetup N) {f : ℕ × Fin N} (hf : f ∈ F.flags) {I : Set ℝ}
    {U : Finset (Fin N)} (hS : F.flagSlope f ∈ I) (hU : f.2 ∈ U) : 0 < F.r I U := by
  rw [F.mem_flags] at hf
  obtain ⟨hx, hPo⟩ := F.exit_isEx hf.1 hf.2
  have hA : f.2 ∈ F.active I ∩ U :=
    mem_inter.2 ⟨(StepSys.mem_active _).2 ⟨F.exit f.1 f.2,
      (StepSys.mem_exSteps _).2 ⟨hx, hS⟩, Or.inl hPo⟩, hU⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos f.2
  have hc : (1 : ℝ) ≤ ((F.active I ∩ U).card : ℝ) := by
    exact_mod_cast card_pos.2 ⟨_, hA⟩
  have h1 := FlagSetup.Bm_nonneg F I U
  have h2 := FlagSetup.B'_nonneg F I U
  have h3 : 0 < ((F.active I ∩ U).card : ℝ) / N := div_pos (by linarith) hN
  unfold FlagSetup.r
  linarith

/-- §5: `r(I, all points) ≤ 1` for every slope set `I`. -/
theorem flag_r_le_one {N : ℕ} (F : FlagSetup N) (I : Set ℝ) : F.r I univ ≤ 1 := by
  have hB : F.Bm I univ = 0 := by
    unfold StepSys.Bm
    have : F.crossSteps I univ = ∅ := by
      ext j; simp [StepSys.mem_crossSteps]
    simp [this]
  have hB' : F.B' I univ = 0 := by
    unfold FlagSetup.B'
    refine sum_eq_zero fun s _ => ?_
    have hsd : ∀ s : Finset (Fin N), s \ univ = ∅ := fun s => by simp
    split_ifs
    · unfold StepSys.cross; simp [hsd]
    · rfl
  unfold FlagSetup.r
  rw [hB, hB', add_zero, add_zero]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · rw [div_le_one (by exact_mod_cast hN)]
    exact_mod_cast ((card_le_univ _).trans_eq (Fintype.card_fin N))

namespace Proc

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-- `Rpos` when the flags of the process are flags of `F` and `r = F.r`. -/
theorem Rpos_of_flags (π : Proc N Φ C) (F : FlagSetup N) (hr : π.r = F.r)
    (hflag : ∀ g, ∃ f ∈ F.flags, π.P g = f.2 ∧ π.S g = F.flagSlope f) : π.Rpos := by
  intro g I U hS hP
  obtain ⟨f, hf, hP', hS'⟩ := hflag g
  rw [hr]
  exact flag_r_pos F hf (by rw [← hS']; exact hS) (by rw [← hP']; exact hP)

/-- `Rinit` when `r = F.r`. -/
theorem Rinit_of_flags (π : Proc N Φ C) (F : FlagSetup N) (hr : π.r = F.r) : π.Rinit := by
  intro s
  rw [hr]
  exact flag_r_le_one F _

/-- **The local masses of a flag setup**: with `q > p ≥ 1` and `Flags.Prop_eq2_1 p` there are constants
`Cq, Cv, C₈ > 0` (independent of `N`, `F` and the process) such that every process whose
coordinates and local mass are those of a `FlagSetup` `F` and whose flags are flags of `F` has
an `RData` with `rr = Proc.rr`. -/
theorem exists_rdata {p q : ℝ} (hp : 1 ≤ p) (h4 : Prop_eq2_1 p) (hq : p < q) :
    ∃ Cq Cv C8 : ℝ, 0 < Cq ∧ 0 < Cv ∧ 0 < C8 ∧
      ∀ (π : Proc N Φ C) (F : FlagSetup N), π.Hyp → π.x = F.x → π.y = F.y → π.r = F.r →
        (∀ g, ∃ f ∈ F.flags, π.P g = f.2 ∧ π.S g = F.flagSlope f) →
        ∃ R : π.model.RData q Cq Cv C8, R.rr = π.rr := by
  obtain ⟨Cq, hCq, h10⟩ := flag_R_eq5_1 hp h4 hq
  obtain ⟨Cv, hCv, h13⟩ := flag_R_eq5_4
  obtain ⟨C8, hC8, h12⟩ := flag_R_eq5_3
  refine ⟨Cq, Cv, C8, hCq, hCv, hC8, fun π F hH hx hy hr hflag => ?_⟩
  have e5_1 : R_eq5_1 π.r q Cq := by rw [hr]; exact h10 F
  have e5_4 : R_eq5_4 π.x π.y π.r Cv := by rw [hx, hy, hr]; exact h13 F
  have e5_3 : R_eq5_3 π.x π.y π.r C8 := by rw [hx, hy, hr]; exact h12 F
  exact ⟨π.rdata hH e5_1 e5_4 e5_3 (π.Rpos_of_flags F hr hflag) (π.Rinit_of_flags F hr), rfl⟩

end Proc

end Process
end Halving
