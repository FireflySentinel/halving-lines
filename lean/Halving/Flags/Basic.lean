module

public import Halving.Flags.Defs

/-!
# §2.1: basic facts about state sequences, exchanges and flags
-/

@[expose] public section

namespace Halving.Flags

open Finset

namespace StepSys

variable {N : ℕ} (S : StepSys N)

theorem mem_M {j : ℕ} {i : Fin N} : i ∈ S.M j ↔ S.θ j < S.σ j * S.x i - S.y i := mem_thrSet

theorem not_mem_M {j : ℕ} (hj : j ≤ S.T) {i : Fin N} :
    i ∉ S.M j ↔ S.σ j * S.x i - S.y i < S.θ j := by
  rw [mem_M, not_lt]
  constructor
  · intro h; exact lt_of_le_of_ne h (S.thr.noTie j (Nat.zero_le _) hj i)
  · exact le_of_lt

theorem σ_lt_σ {α β : ℕ} (hαβ : α < β) (hβ : β ≤ S.T) : S.σ α < S.σ β := by
  induction β with
  | zero => omega
  | succ β ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hαβ with h | h
    · exact (ih h (by omega)).trans (S.thr.mono β (Nat.zero_le _) (by omega))
    · subst h; exact S.thr.mono α (Nat.zero_le _) (by omega)

theorem σ_le_σ {α β : ℕ} (hαβ : α ≤ β) (hβ : β ≤ S.T) : S.σ α ≤ S.σ β := by
  rcases eq_or_lt_of_le hαβ with h | h
  · rw [h]
  · exact (S.σ_lt_σ h hβ).le

theorem ex_facts {j : ℕ} (h : S.IsEx j) :
    S.out j ∈ S.M j ∧ S.out j ∉ S.M (j + 1) ∧ S.inn j ∉ S.M j ∧ S.inn j ∈ S.M (j + 1) := by
  rcases S.step j h.1 with h' | ⟨ho, hi, he⟩
  · exact absurd h' h.2
  · have hne : S.out j ≠ S.inn j := fun e => hi (e ▸ ho)
    refine ⟨ho, ?_, hi, ?_⟩
    · change S.out j ∉ thrSet S.x S.y S.σ S.θ (j + 1)
      rw [he]; simp [hne]
    · change S.inn j ∈ thrSet S.x S.y S.σ S.θ (j + 1)
      rw [he]; simp

theorem out_ne_inn {j : ℕ} (h : S.IsEx j) : S.out j ≠ S.inn j := fun e =>
  (S.ex_facts h).2.2.1 (e ▸ (S.ex_facts h).1)

theorem M_succ_eq {j : ℕ} (hj : j < S.T) (h : ¬ S.IsEx j) : S.M (j + 1) = S.M j := by
  by_contra h'; exact h ⟨hj, h'⟩

theorem mem_succ_iff {j : ℕ} (hj : j < S.T) {i : Fin N}
    (hi : S.IsEx j → i ≠ S.out j ∧ i ≠ S.inn j) : i ∈ S.M (j + 1) ↔ i ∈ S.M j := by
  by_cases hx : S.IsEx j
  · rcases S.step j hj with h' | ⟨_, _, he⟩
    · exact absurd h' hx.2
    · change i ∈ thrSet S.x S.y S.σ S.θ (j + 1) ↔ i ∈ thrSet S.x S.y S.σ S.θ j
      rw [he]; simp [(hi hx).1, (hi hx).2]
  · rw [S.M_succ_eq hj hx]

theorem leave_eq_out {j : ℕ} (hj : j < S.T) {i : Fin N} (h1 : i ∈ S.M j) (h2 : i ∉ S.M (j + 1)) :
    S.IsEx j ∧ i = S.out j := by
  have hx : S.IsEx j := ⟨hj, fun e => h2 (e ▸ h1)⟩
  refine ⟨hx, ?_⟩
  by_contra hne
  have hni : i ≠ S.inn j := fun e => (S.ex_facts hx).2.2.1 (e ▸ h1)
  exact h2 ((S.mem_succ_iff hj (fun _ => ⟨hne, hni⟩)).mpr h1)

theorem enter_eq_inn {j : ℕ} (hj : j < S.T) {i : Fin N} (h1 : i ∉ S.M j) (h2 : i ∈ S.M (j + 1)) :
    S.IsEx j ∧ i = S.inn j := by
  have hx : S.IsEx j := ⟨hj, fun e => h1 (e ▸ h2)⟩
  refine ⟨hx, ?_⟩
  by_contra hne
  have hno : i ≠ S.out j := fun e => (S.ex_facts hx).2.1 (e ▸ h2)
  exact h1 ((S.mem_succ_iff hj (fun _ => ⟨hno, hne⟩)).mp h2)

/-- A predicate true at `α` and false at `β ≥ α` switches off at some `j ∈ [α, β)`. -/
theorem exists_switch (P : ℕ → Prop) {α β : ℕ} (hαβ : α ≤ β) (hα : P α) (hβ : ¬ P β) :
    ∃ j, α ≤ j ∧ j < β ∧ P j ∧ ¬ P (j + 1) := by
  induction β with
  | zero => exact absurd (by rwa [Nat.le_zero.mp hαβ] at hα) hβ
  | succ β ih =>
    rcases eq_or_lt_of_le hαβ with h | h
    · exact absurd (h ▸ hα) hβ
    · by_cases hP : P β
      · exact ⟨β, by omega, by omega, hP, hβ⟩
      · obtain ⟨j, h1, h2, h3, h4⟩ := ih (by omega) hP
        exact ⟨j, h1, by omega, h3, h4⟩

/-- A point marked at `α` and unmarked at `β ≥ α` leaves through an exchange in `[α, β)`. -/
theorem exists_exit {α β : ℕ} (hαβ : α ≤ β) (hβ : β ≤ S.T) {i : Fin N} (h1 : i ∈ S.M α)
    (h2 : i ∉ S.M β) : ∃ j, α ≤ j ∧ j < β ∧ S.IsEx j ∧ i = S.out j := by
  obtain ⟨j, h3, h4, h5, h6⟩ := exists_switch (fun j => i ∈ S.M j) hαβ h1 h2
  exact ⟨j, h3, h4, S.leave_eq_out (by omega) h5 h6⟩

/-- A point unmarked at `α` and marked at `β ≥ α` enters through an exchange in `[α, β)`. -/
theorem exists_entry {α β : ℕ} (hαβ : α ≤ β) (hβ : β ≤ S.T) {i : Fin N} (h1 : i ∉ S.M α)
    (h2 : i ∈ S.M β) : ∃ j, α ≤ j ∧ j < β ∧ S.IsEx j ∧ i = S.inn j := by
  obtain ⟨j, h3, h4, h5, h6⟩ := exists_switch (fun j => i ∉ S.M j) hαβ h1 (not_not.mpr h2)
  exact ⟨j, h3, h4, S.enter_eq_inn (by omega) h5 (not_not.mp h6)⟩

/-- Exchanges move from the smaller to the larger `x`. -/
theorem x_out_lt_x_inn {j : ℕ} (h : S.IsEx j) : S.x (S.out j) < S.x (S.inn j) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.ex_facts h
  rw [S.mem_M] at h1 h4
  rw [S.not_mem_M (by have := h.1; omega)] at h2
  rw [S.not_mem_M (by have := h.1; omega)] at h3
  have hσ : S.σ j < S.σ (j + 1) := S.thr.mono j (Nat.zero_le _) h.1
  by_contra hc
  push Not at hc
  nlinarith

theorem exSlope_mem {j : ℕ} (h : S.IsEx j) : S.σ j < S.exSlope j ∧ S.exSlope j < S.σ (j + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.ex_facts h
  rw [S.mem_M] at h1 h4
  rw [S.not_mem_M (by have := h.1; omega)] at h2
  rw [S.not_mem_M (by have := h.1; omega)] at h3
  have hx := S.x_out_lt_x_inn h
  have hpos : 0 < S.x (S.inn j) - S.x (S.out j) := by linarith
  unfold exSlope
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- At the slope of an exchange the two exchanged points have equal value. -/
theorem val_out_eq_val_inn {j : ℕ} (h : S.IsEx j) :
    S.val (S.out j) (S.exSlope j) = S.val (S.inn j) (S.exSlope j) := by
  have hx := S.x_out_lt_x_inn h
  have hne : S.x (S.inn j) - S.x (S.out j) ≠ 0 := by linarith
  unfold val exSlope
  field_simp
  ring

theorem exSlope_lt {j j' : ℕ} (h : S.IsEx j) (h' : S.IsEx j') (hjj : j < j') :
    S.exSlope j < S.exSlope j' :=
  lt_trans (S.exSlope_mem h).2 (lt_of_le_of_lt
    (S.σ_le_σ (show j + 1 ≤ j' by omega) (by have := h'.1; omega)) (S.exSlope_mem h').1)

theorem exSlope_le_iff {j j' : ℕ} (h : S.IsEx j) (h' : S.IsEx j') :
    S.exSlope j ≤ S.exSlope j' ↔ j ≤ j' := by
  constructor
  · intro hs; by_contra hc; push Not at hc; exact absurd hs (not_le.mpr (S.exSlope_lt h' h hc))
  · intro hjj
    rcases eq_or_lt_of_le hjj with e | e
    · rw [e]
    · exact (S.exSlope_lt h h' e).le

/-- (2.3): at the slope `S` of an exchange, `a(S) = S x_P - y_P` (`P` the leaving point)
separates the points marked on both sides of the exchange from those marked on neither. -/
theorem sep_at_exSlope {j : ℕ} (h : S.IsEx j) (i : Fin N) :
    (i ∈ S.M j → i ∈ S.M (j + 1) → S.val (S.out j) (S.exSlope j) < S.val i (S.exSlope j)) ∧
    (i ∉ S.M j → i ∉ S.M (j + 1) → S.val i (S.exSlope j) < S.val (S.out j) (S.exSlope j)) := by
  have hm := S.exSlope_mem h
  have hs := S.sep j h.1 h.2 (S.exSlope j) ⟨hm.1.le, hm.2.le⟩ i
  have he := S.val_out_eq_val_inn h
  unfold val at he ⊢
  rw [← he, min_self, max_self] at hs
  exact hs

theorem card_M (j : ℕ) (hj : j ≤ S.T) : (S.M j).card = (S.M 0).card :=
  S.thr.rank j (Nat.zero_le _) hj

theorem card_sdiff_comm {α β : ℕ} (hα : α ≤ S.T) (hβ : β ≤ S.T) :
    (S.M α \ S.M β).card = (S.M β \ S.M α).card := by
  have h1 := Finset.card_sdiff_add_card_inter (S.M α) (S.M β)
  have h2 := Finset.card_sdiff_add_card_inter (S.M β) (S.M α)
  rw [Finset.inter_comm] at h2
  have := S.card_M α hα
  have := S.card_M β hβ
  omega

end StepSys

namespace FlagSetup

variable {N : ℕ} (F : FlagSetup N)

theorem mem_L {t : ℕ} {P : Fin N} : P ∈ F.L t ↔ P ∈ F.M (F.u t) ∧ P ∉ F.M (F.v t) := by
  unfold L; exact Finset.mem_sdiff

theorem card_L {t : ℕ} (ht : t < F.m) : (F.L t).card = F.c := F.dist t ht

theorem card_G {t : ℕ} (ht : t < F.m) : (F.G t).card = F.c := by
  rw [← F.card_L ht]; unfold G L
  exact F.card_sdiff_comm (F.vT t ht) ((F.uv t ht).le.trans (F.vT t ht))

theorem exit_isEx {t : ℕ} (ht : t < F.m) {P : Fin N} (hP : P ∈ F.L t) :
    F.IsEx (F.exit t P) ∧ P = F.out (F.exit t P) := by
  obtain ⟨_, h2, h3, h4⟩ := F.exit_spec t ht P hP
  exact F.leave_eq_out (lt_of_lt_of_le h2 (F.vT t ht)) h3 h4

theorem exit_mem {t : ℕ} (ht : t < F.m) {P : Fin N} (hP : P ∈ F.L t) :
    F.u t ≤ F.exit t P ∧ F.exit t P < F.v t := by
  obtain ⟨h1, h2, _, _⟩ := F.exit_spec t ht P hP
  exact ⟨h1, h2⟩

theorem v_le_u {t t' : ℕ} (htt : t < t') (ht' : t' < F.m) : F.v t ≤ F.u t' := by
  induction t' with
  | zero => omega
  | succ t' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp htt with h | h
    · exact (ih h (by omega)).trans ((F.uv t' (by omega)).le.trans (F.vu t' ht'))
    · subst h; exact F.vu t ht'

theorem mem_flags {f : ℕ × Fin N} : f ∈ F.flags ↔ f.1 < F.m ∧ f.2 ∈ F.L f.1 := by
  classical
  unfold flags; simp

/-- The flag slope lies strictly inside its window. -/
theorem flagSlope_mem {f : ℕ × Fin N} (hf : f ∈ F.flags) :
    F.σ (F.u f.1) < F.flagSlope f ∧ F.flagSlope f < F.σ (F.v f.1) := by
  rw [mem_flags] at hf
  obtain ⟨hx, _⟩ := F.exit_isEx hf.1 hf.2
  obtain ⟨h1, h2⟩ := F.exit_mem hf.1 hf.2
  have hm := F.exSlope_mem hx
  have hT := F.vT f.1 hf.1
  exact ⟨(F.σ_le_σ h1 (by omega)).trans_lt hm.1, hm.2.trans_le (F.σ_le_σ (by omega) hT)⟩

/-- The order of the flag slopes agrees with the order of the windows. -/
theorem flagSlope_lt {f f' : ℕ × Fin N} (hf : f ∈ F.flags) (hf' : f' ∈ F.flags) (h : f.1 < f'.1) :
    F.flagSlope f < F.flagSlope f' := by
  have h1 := F.flagSlope_mem hf
  have h2 := F.flagSlope_mem hf'
  have hm' := (F.mem_flags.mp hf').1
  exact h1.2.trans_le ((F.σ_le_σ (F.v_le_u h hm') ((F.uv f'.1 hm').le.trans (F.vT f'.1 hm'))).trans
    h2.1.le)

/-- (2.3): `a(S) = S x_P - y_P` is the separating value at the slope of the flag. -/
theorem aS_sep {f : ℕ × Fin N} (hf : f ∈ F.flags) (i : Fin N) :
    (i ∈ F.M (F.exit f.1 f.2) → i ∈ F.M (F.exit f.1 f.2 + 1) → F.aS f < F.val i (F.flagSlope f)) ∧
    (i ∉ F.M (F.exit f.1 f.2) → i ∉ F.M (F.exit f.1 f.2 + 1) →
      F.val i (F.flagSlope f) < F.aS f) := by
  rw [mem_flags] at hf
  obtain ⟨hx, hP⟩ := F.exit_isEx hf.1 hf.2
  have := F.sep_at_exSlope hx i
  unfold aS flagSlope
  unfold StepSys.val at this ⊢
  rw [← hP] at this
  exact this

/-- All flags have the same probability `1/(mc)`; there are `mc ≤ mN` of them. -/
theorem card_flags : F.flags.card = F.m * F.c := by
  classical
  have : F.flags = Finset.map
      ⟨fun f : (_ : ℕ) × Fin N => (f.1, f.2), fun a b h => by
        simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)⟩
      ((range F.m).sigma (fun t => F.L t)) := by
    ext ⟨t, P⟩
    simp only [mem_flags, mem_map, mem_sigma, mem_range, Sigma.exists]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨t, P, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨a, b, ⟨h1, h2⟩, h⟩
      cases h
      exact ⟨h1, h2⟩
  rw [this, card_map, card_sigma, Finset.sum_congr rfl (fun t ht => F.card_L (mem_range.mp ht))]
  simp

/-- The rank satisfies `1 ≤ k < N` as soon as there is a window. -/
theorem rank_pos_lt (hm : 0 < F.m) : 0 < (F.M 0).card ∧ (F.M 0).card < N := by
  have hu := (F.uv 0 hm).le.trans (F.vT 0 hm)
  have hc := F.c_pos
  rw [← F.card_M (F.u 0) hu]
  constructor
  · obtain ⟨P, hP⟩ := Finset.card_pos.mp (show 0 < (F.L 0).card by rw [F.card_L hm]; exact hc)
    exact Finset.card_pos.mpr ⟨P, (F.mem_L.mp hP).1⟩
  · obtain ⟨Q, hQ⟩ := Finset.card_pos.mp (show 0 < (F.G 0).card by rw [F.card_G hm]; exact hc)
    have hQ' : Q ∉ F.M (F.u 0) := (Finset.mem_sdiff.mp hQ).2
    calc (F.M (F.u 0)).card < (Finset.univ : Finset (Fin N)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
            fun h => hQ' (h ▸ Finset.mem_univ Q)⟩)
      _ = N := by simp

theorem card_flags_le : F.flags.card ≤ F.m * N := by
  classical
  calc F.flags.card ≤ (range F.m ×ˢ (univ : Finset (Fin N))).card := card_filter_le _ _
    _ = F.m * N := by simp

end FlagSetup

end Halving.Flags
