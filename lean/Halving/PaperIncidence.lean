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

end PaperIncidence

open PaperIncidence in
set_option maxHeartbeats 4000000 in
theorem Proof.paper_incidence {α γ g κx A Λ ε₁ : ℝ} {r₀ : ℕ}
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
  obtain ⟨B₀, hB₀⟩ := Prop7_1.prop7_1 (r0 := r₀ - 1) hα0 hα1
    ⟨hγ0, hγ1⟩ ⟨hg0, hg1⟩ ⟨hκ0, hκ1⟩ hA hΛ hε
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
