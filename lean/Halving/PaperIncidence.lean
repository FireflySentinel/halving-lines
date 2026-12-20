module

public import Halving.Prop7_1
public import Halving.PaperIncidence.Defs

@[expose] public section

noncomputable section

open Classical Finset

namespace Halving
namespace PaperIncidence

variable {Ω : Type} [Fintype Ω]

variable (σ : Ω → ℝ) (x y S : Ω → ℝ) (n : Ω → ℕ) (balanced : ℕ → ℤ → Prop)

private theorem good_eq {α γ : ℝ} {r₀ : ℕ} (hr : 1 ≤ r₀) (i : ℕ) (f : Ω) :
    good σ x y S balanced α γ r₀ i f ↔
      Prop7_1.good σ (point x y) S balanced α γ (r₀ - 1) i f := by
  have h₁ : i + 1 + (r₀ - 1) = i + r₀ := by omega
  have h₂ : r₀ - 1 + 1 = r₀ := by omega
  unfold good Prop7_1.good
  rw [h₁, h₂]

private theorem goodPositions_eq {α γ : ℝ} {r₀ : ℕ} (hr : 1 ≤ r₀) (f : Ω) :
    goodPositions σ x y S n balanced α γ r₀ f =
      Prop7_1.Gset σ (point x y) S n balanced α γ (r₀ - 1) f := by
  ext i
  simp only [goodPositions, Prop7_1.Gset, mem_filter]
  rw [good_eq σ x y S balanced hr]

private theorem goodPositions_one {α γ : ℝ} (hγ : 0 < γ) (f : Ω) :
    goodPositions σ x y S n balanced α γ 1 f = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨_, _, kL, kR, hL, hR, _, _, hgap⟩ := Finset.mem_filter.mp hi
  norm_num at hL hR hgap
  rw [hL, hR] at hgap
  push_cast at hgap
  linarith

end PaperIncidence

open PaperIncidence in
set_option maxHeartbeats 4000000 in
theorem paper_incidence {α γ g κx A Λ ε₁ : ℝ} {r₀ : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hr₀ : 1 ≤ r₀)
    (hg0 : 0 < g) (hg1 : g < 1) (hκ0 : 0 < κx) (hκ1 : κx < 1)
    (hA : 1 ≤ A) (hΛ : 1 ≤ Λ) (hε : 0 < ε₁) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ∃ C_B : ℝ, ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ∀ {Ω : Type} [Fintype Ω] (σ : Ω → ℝ) (x y S : Ω → ℝ) (n : Ω → ℕ)
        (balanced : ℕ → ℤ → Prop),
        (∀ f, 0 < σ f) → (∑ f, σ f = 1) →
        (∀ f, 0 ≤ x f ∧ x f < 1) → (∀ f, 0 ≤ S f ∧ S f < 1) →
        (∀ f f', Prop7_1.scell S (n f) f' = Prop7_1.scell S (n f) f → n f' = n f) →
        (∀ f i, balanced i (Prop7_1.scell S i f) → i < n f) →
        (∀ f, ((range (n f)).filter (fun i => balanced i (Prop7_1.scell S i f))).card ≤ K) →
      ∃ (E : Set Ω) (X : Ω → Finset ℕ),
        Covariance.mass σ E ≤ ε₁ ∧ ∑ f, σ f * ((X f).card : ℝ) ≤ C_B ∧
        ∀ f, f ∉ E → g * K ≤ ((goodPositions σ x y S n balanced α γ r₀ f).card : ℝ) →
          ∀ a : ℝ, satisfiesCover σ x y S n balanced α γ r₀ B (Prop7_1.nu α g) Λ K f a →
          ∀ j, Prop7_1.Admissible σ x Λ K j f → ∀ f', f' ∈ Prop7_1.Rset x y S n A j f →
          κx / 2 ^ j ≤ |x f - x f'| → j ∉ X f → j ∉ X f' →
            a + 4 * Prop7_1.nu α g * K ≤ -Real.logb 2 (Covariance.mass σ (Prop7_1.Rset x y S n A j f)) := by
  classical
  by_cases hr : r₀ = 1
  · subst r₀
    refine ⟨1, fun B hB => ⟨0, 1, fun K hK => ?_⟩⟩
    intro Ω _ σ x y S n balanced hσ hsum hx hS hstop hbal hKbal
    refine ⟨∅, fun _ => ∅, ?_, by simp, ?_⟩
    · simpa [Covariance.mass] using hε.le
    · intro f hf hgood
      rw [goodPositions_one σ x y S n balanced hγ0] at hgood
      simp only [card_empty, Nat.cast_zero] at hgood
      have hKpos : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      exact (not_le_of_gt (mul_pos hg0 hKpos) hgood).elim
  · have hr' : 1 ≤ r₀ - 1 := by omega
    obtain ⟨B₀, hB₀⟩ := Prop7_1.prop7_1 hα0 hα1 hγ0 hγ1 hr' hg0 hg1 hκ0 hκ1 hA hΛ hε
    refine ⟨B₀, fun B hB => ?_⟩
    obtain ⟨C_B, K₀, hK₀⟩ := hB₀ B hB
    refine ⟨C_B, K₀, fun K hK => ?_⟩
    intro Ω _ σ x y S n balanced hσ hsum hx hS hstop hbal hKbal
    have hy : Prop7_1.Hyp σ (point x y) x y S n balanced K :=
      ⟨fun f => (hσ f).le, hsum, hx, hS, fun f f' h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
        hbal, hKbal⟩
    obtain ⟨E, X, hE, hX, hmain⟩ := hK₀ K hK σ (point x y) x y S n balanced hy
    refine ⟨E, X, hE, hX, ?_⟩
    intro f hf hgood a ha j hadm f' hf' hsep hj hj'
    rw [goodPositions_eq σ x y S n balanced hr₀] at hgood
    obtain ⟨ha0, haΛ, hcover⟩ := ha
    have hcover' : Prop7_1.Cover σ (point x y) S n balanced α γ (r₀ - 1) B (Prop7_1.nu α g) Λ K f a := by
      intro E hEn hEg
      simpa only [goodPositions_eq σ x y S n balanced hr₀] using hcover E hEn hEg
    exact hmain f (hσ f).ne' hf hgood a ha0 haΛ hcover' j hadm f' (hσ f').ne' hf' hsep hj hj'

end Halving
