module

public import Halving.Prop6_2.RandomChoices
public import Halving.Prop3_1

/-!
# Proposition 6.2: Proposition 3.1 at the start of the segments

Proposition 3.1 (`Prop3_1.prop3_1`) is applied, at the start of every segment `l+1` and for every
history `h` after `l` segments, to the law `σ` of the flag given `h` on the atom
`{g // hist l g = h}`, with the normalised coordinates of §6.3 (start slope cell and root
rectangle of the segment `[0,1)`), the stopping depth = relative depth of the final cell, and the
major cells of the tree model.  The exceptional set `ℰ` and depths `𝒳` are chosen by
`Classical.choose` from the data of the segment (`sdOf`), so they only depend on the first segments
and on the shifts of the segment (`Eset62_ss`, `Xset62_ss`); (3.2) gives `Eset62_mass`,
`Xset62_mass`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Prop6_2

open Finset Process HorizInfo

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

/-! ## Proposition 3.1 for fixed `B, C_B, K` -/

/-- The conclusion of Proposition 3.1 for given `E, 𝒳`. -/
def P31Body {Ω ρ : Type} [Fintype Ω] [DecidableEq ρ] (α γ gg κx A Λ ε : ℝ) (r0 B : ℕ) (CB : ℝ)
    (K : ℕ) (σ : Ω → ℝ) (P : Ω → ρ) (x y S : Ω → ℝ) (n : Ω → ℕ) (major : ℕ → ℤ → Prop)
    (E : Set Ω) (X : Ω → Finset ℕ) : Prop :=
  Covariance.mass σ E ≤ ε ∧ ∑ f, σ f * ((X f).card : ℝ) ≤ CB ∧
    ∀ f, σ f ≠ 0 → f ∉ E → gg * K ≤ ((Prop3_1.Gset σ P S n major α γ r0 f).card : ℝ) →
    ∀ a : ℝ, 0 ≤ a → a ≤ Λ * K → Prop3_1.Cover σ P S n major α γ r0 B (Prop3_1.nu α gg) Λ K f a →
    ∀ j, Prop3_1.Admissible σ x Λ K j f → ∀ f', σ f' ≠ 0 → f' ∈ Prop3_1.Rset x y S n A j f →
    κx / 2 ^ j ≤ |x f - x f'| → j ∉ X f → j ∉ X f' →
      a + 4 * Prop3_1.nu α gg * K ≤ -Real.logb 2 (Covariance.mass σ (Prop3_1.Rset x y S n A j f))

/-- **Proposition 3.1 for fixed `B`, `C_B` and `K`.** -/
def P31Concl (α γ gg κx A Λ ε : ℝ) (r0 B : ℕ) (CB : ℝ) (K : ℕ) : Prop :=
  ∀ {Ω ρ : Type} [Fintype Ω] [DecidableEq ρ] (σ : Ω → ℝ) (P : Ω → ρ) (x y S : Ω → ℝ)
    (n : Ω → ℕ) (major : ℕ → ℤ → Prop),
    Prop3_1.Hyp σ P x y S n major K →
    ∃ (E : Set Ω) (X : Ω → Finset ℕ), P31Body α γ gg κx A Λ ε r0 B CB K σ P x y S n major E X

/-- **Proposition 3.1** (`Prop3_1.prop3_1`) in the form `P31Concl`. -/
theorem exists_P31Concl {α γ gg κx A Λ ε : ℝ} {r0 : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hr0 : 1 ≤ r0) (hg0 : 0 < gg) (hg1 : gg < 1) (hκ0 : 0 < κx)
    (hκ1 : κx < 1) (hA : 1 ≤ A) (hΛ : 1 ≤ Λ) (hε : 0 < ε) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ∃ CB : ℝ, ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      P31Concl α γ gg κx A Λ ε r0 B CB K := by
  obtain ⟨B₀, h⟩ := Prop3_1.prop3_1 hα0 hα1 hγ0 hγ1 hr0 hg0 hg1 hκ0 hκ1 hA hΛ hε
  refine ⟨B₀, fun B hB => ?_⟩
  obtain ⟨CB, K₀, hK⟩ := h B hB
  refine ⟨CB, K₀, fun K hK' => ?_⟩
  intro Ω ρ _ _ σ P x y S n major hy
  obtain ⟨E, X, h1, h2, h3⟩ := hK K hK' σ P x y S n major hy
  exact ⟨E, X, h1, h2, h3⟩

/-! ## The data of a segment -/

/-- The data of segment `l+1` of a process, as functions of the flag: the history after `l`
segments, the flag weights, the points, the normalised coordinates, the relative depth of the
final cell and the major positions. -/
structure SD (N : ℕ) (Φ H : Type) where
  hist : Φ → H
  μ : Φ → ℝ
  P : Φ → Fin N
  x : Φ → ℝ
  y : Φ → ℝ
  S : Φ → ℝ
  n : Φ → ℕ
  maj : ℕ → Φ → Prop

namespace SD

variable {H : Type} (d : SD N Φ H)

/-- The atom of the history `h`. -/
abbrev Om (h : H) : Type := {g : Φ // d.hist g = h}

/-- One fixed `Fintype` instance on the atoms (classical decidability), used everywhere. -/
noncomputable instance (priority := high) instFintypeOm (h : H) : Fintype (d.Om h) :=
  @Subtype.fintype Φ (fun g => d.hist g = h) (fun _ => Classical.propDecidable _) _

/-- Its mass. -/
def hm (h : H) : ℝ := ∑ g ∈ univ.filter (fun g => d.hist g = h), d.μ g

/-- The law `σ` given the history `h`. -/
def σ (h : H) (f : d.Om h) : ℝ := d.μ f.1 / d.hm h

def Pf (h : H) (f : d.Om h) : Fin N := d.P f.1
def xf (h : H) (f : d.Om h) : ℝ := d.x f.1
def yf (h : H) (f : d.Om h) : ℝ := d.y f.1
def Sf (h : H) (f : d.Om h) : ℝ := d.S f.1
def nf (h : H) (f : d.Om h) : ℕ := d.n f.1

/-- The major cells: depth `i` and index `k` of a major position of some flag of the atom. -/
def major (h : H) (i : ℕ) (k : ℤ) : Prop :=
  ∃ f : d.Om h, Covariance.dcell i (d.S f.1) = k ∧ d.maj i f.1

/-- The hypotheses of §3 on the atom of `h`. -/
def Hy (h : H) (K : ℕ) : Prop :=
  Prop3_1.Hyp (d.σ h) (d.Pf h) (d.xf h) (d.yf h) (d.Sf h) (d.nf h) (d.major h) K

variable {α γ gg κx A Λ ε : ℝ} {r0 B : ℕ} {CB : ℝ} {K : ℕ}

/-- The exceptional set and depths chosen by Proposition 3.1 on the atom of `h`. -/
def EX (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) (h : H) :
    Set (d.Om h) × (d.Om h → Finset ℕ) :=
  if hy : d.Hy h K then
    (Classical.choose (hP (d.σ h) (d.Pf h) (d.xf h) (d.yf h) (d.Sf h) (d.nf h) (d.major h) hy),
      Classical.choose (Classical.choose_spec
        (hP (d.σ h) (d.Pf h) (d.xf h) (d.yf h) (d.Sf h) (d.nf h) (d.major h) hy)))
  else (∅, fun _ => ∅)

theorem EX_spec (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) (h : H) (hy : d.Hy h K) :
    P31Body α γ gg κx A Λ ε r0 B CB K (d.σ h) (d.Pf h) (d.xf h) (d.yf h) (d.Sf h) (d.nf h)
      (d.major h) (d.EX hP h).1 (d.EX hP h).2 := by
  unfold EX
  rw [dif_pos hy]
  exact Classical.choose_spec (Classical.choose_spec
    (hP (d.σ h) (d.Pf h) (d.xf h) (d.yf h) (d.Sf h) (d.nf h) (d.major h) hy))

/-- `f ∈ ℰ` for the flag `g` at its own history. -/
def Eg (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) (g : Φ) : Prop :=
  (⟨g, rfl⟩ : d.Om (d.hist g)) ∈ (d.EX hP (d.hist g)).1

/-- `𝒳(f)` for the flag `g` at its own history. -/
def Xg (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) (g : Φ) : Finset ℕ :=
  (d.EX hP (d.hist g)).2 ⟨g, rfl⟩

theorem EX_cast (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) {h₁ h₂ : H} (e : h₁ = h₂) (g : Φ)
    (e₁ : d.hist g = h₁) :
    ((d.EX hP h₁).2 ⟨g, e₁⟩ = (d.EX hP h₂).2 ⟨g, e₁.trans e⟩) ∧
      ((⟨g, e₁⟩ : d.Om h₁) ∈ (d.EX hP h₁).1 ↔ (⟨g, e₁.trans e⟩ : d.Om h₂) ∈ (d.EX hP h₂).1) := by
  subst e
  exact ⟨rfl, Iff.rfl⟩

theorem Xg_eq (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) {g g' : Φ} (e : d.hist g' = d.hist g) :
    d.Xg hP g' = (d.EX hP (d.hist g)).2 ⟨g', e⟩ :=
  (d.EX_cast hP e g' rfl).1

theorem Eg_iff (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) {g g' : Φ} (e : d.hist g' = d.hist g) :
    d.Eg hP g' ↔ (⟨g', e⟩ : d.Om (d.hist g)) ∈ (d.EX hP (d.hist g)).1 :=
  (d.EX_cast hP e g' rfl).2

/-! ### Summing over the histories -/

theorem hm_pos (hμ : ∀ g, 0 < d.μ g) (g : Φ) : 0 < d.hm (d.hist g) :=
  lt_of_lt_of_le (hμ g) (single_le_sum (fun g' _ => (hμ g').le) (mem_filter.2 ⟨mem_univ _, rfl⟩))

/-- A sum over the flags regrouped by the histories, with the law `σ` of each atom. -/
theorem sum_by_hist (hμ : ∀ g, 0 < d.μ g) (F : ∀ h : H, d.Om h → ℝ) :
    ∑ g, d.μ g * F (d.hist g) ⟨g, rfl⟩ =
      ∑ h ∈ univ.image d.hist, d.hm h * ∑ f : d.Om h, d.σ h f * F h f := by
  set G : H → Φ → ℝ := fun h g => if hg : d.hist g = h then F h ⟨g, hg⟩ else 0 with hG
  have e1 : ∀ g, F (d.hist g) ⟨g, rfl⟩ = G (d.hist g) g := fun g => by simp only [hG, dif_pos]
  have e2 : ∀ h ∈ univ.image d.hist, d.hm h * ∑ f : d.Om h, d.σ h f * F h f =
      ∑ g ∈ univ.filter (fun g => d.hist g = h), d.μ g * G h g := by
    intro h hh
    obtain ⟨g₀, -, rfl⟩ := mem_image.1 hh
    have hpos := d.hm_pos hμ g₀
    have e3 : ∑ f : d.Om (d.hist g₀), d.σ (d.hist g₀) f * F (d.hist g₀) f =
        ∑ f : d.Om (d.hist g₀), d.μ f.1 * G (d.hist g₀) f.1 / d.hm (d.hist g₀) := by
      refine sum_congr rfl fun f _ => ?_
      have : G (d.hist g₀) f.1 = F (d.hist g₀) f := by simp only [hG, dif_pos f.2]
      rw [this]; unfold σ; ring
    rw [e3, ← sum_div, mul_div_cancel₀ _ hpos.ne']
    exact (Finset.sum_subtype (univ.filter (fun g => d.hist g = d.hist g₀))
      (fun g => by simp) (fun g => d.μ g * G (d.hist g₀) g)).symm
  rw [sum_congr rfl e2]
  have e4 : ∀ x ∈ univ.image d.hist, ∑ g ∈ univ.filter (fun g => d.hist g = x), d.μ g * G x g =
      ∑ g ∈ univ.filter (fun g => d.hist g = x), d.μ g * G (d.hist g) g :=
    fun x _ => sum_congr rfl fun g hg => by rw [(mem_filter.1 hg).2]
  rw [sum_congr rfl e4, sum_fiberwise_of_maps_to (fun g _ => mem_image_of_mem d.hist (mem_univ g))
    (fun g => d.μ g * G (d.hist g) g)]
  exact sum_congr rfl fun g _ => by rw [e1]

theorem sum_σ (hμ : ∀ g, 0 < d.μ g) (g₀ : Φ) :
    ∑ f : d.Om (d.hist g₀), d.σ (d.hist g₀) f = 1 := by
  have hpos := d.hm_pos hμ g₀
  unfold σ
  rw [← sum_div, div_eq_one_iff_eq hpos.ne']
  exact (Finset.sum_subtype (univ.filter (fun g => d.hist g = d.hist g₀)) (fun g => by simp)
    d.μ).symm

theorem sum_hm (hμ : ∀ g, 0 < d.μ g) : ∑ h ∈ univ.image d.hist, d.hm h = ∑ g, d.μ g := by
  unfold hm
  exact sum_fiberwise_of_maps_to (fun g _ => mem_image_of_mem d.hist (mem_univ g)) d.μ

/-- **(3.2), first half, summed over the histories**: `Σ μ(g) 1{g ∈ ℰ} ≤ ε Σ μ`. -/
theorem sum_Eg_le (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) (hμ : ∀ g, 0 < d.μ g)
    (hy : ∀ g, d.Hy (d.hist g) K) (hε : 0 ≤ ε) :
    ∑ g, d.μ g * (if d.Eg hP g then (1 : ℝ) else 0) ≤ ε * ∑ g, d.μ g := by
  have e := d.sum_by_hist hμ (fun h f => if f ∈ (d.EX hP h).1 then (1 : ℝ) else 0)
  have e0 : ∑ g, d.μ g * (if d.Eg hP g then (1 : ℝ) else 0) =
      ∑ g, d.μ g * (fun h (f : d.Om h) => if f ∈ (d.EX hP h).1 then (1 : ℝ) else 0)
        (d.hist g) ⟨g, rfl⟩ := rfl
  rw [e0, e, ← sum_hm d hμ, mul_sum]
  refine sum_le_sum fun h hh => ?_
  obtain ⟨g₀, -, rfl⟩ := mem_image.1 hh
  have hs := (d.EX_spec hP (d.hist g₀) (hy g₀)).1
  have hpos := d.hm_pos hμ g₀
  rw [mul_comm ε]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hs) hpos.le
  unfold Covariance.mass
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : f ∈ (d.EX hP (d.hist g₀)).1
  · rw [if_pos hf, Set.indicator_of_mem hf, mul_one]
  · rw [if_neg hf, Set.indicator_of_notMem hf, mul_zero]

/-- **(3.2), second half, summed over the histories**: `Σ μ(g) |𝒳(g)| ≤ C_B Σ μ`. -/
theorem sum_Xg_le (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) (hμ : ∀ g, 0 < d.μ g)
    (hy : ∀ g, d.Hy (d.hist g) K) (hCB : 0 ≤ CB) :
    ∑ g, d.μ g * ((d.Xg hP g).card : ℝ) ≤ CB * ∑ g, d.μ g := by
  have e := d.sum_by_hist hμ (fun h f => (((d.EX hP h).2 f).card : ℝ))
  have e0 : ∑ g, d.μ g * ((d.Xg hP g).card : ℝ) =
      ∑ g, d.μ g * (fun h (f : d.Om h) => (((d.EX hP h).2 f).card : ℝ)) (d.hist g) ⟨g, rfl⟩ := rfl
  rw [e0, e, ← sum_hm d hμ, mul_sum]
  refine sum_le_sum fun h hh => ?_
  obtain ⟨g₀, -, rfl⟩ := mem_image.1 hh
  have hs := (d.EX_spec hP (d.hist g₀) (hy g₀)).2.1
  have hpos := d.hm_pos hμ g₀
  rw [mul_comm CB]
  exact mul_le_mul_of_nonneg_left hs hpos.le

end SD

/-! ## The data of segment `l+1` of a process -/

/-- **The data of segment `l+1`** of the process `π` (§6.3 coordinates, `dep` the depth of the
angle cells, major positions with smaller branch `≥ λ₀` in the flag tree `T` of the tree model). -/
def sdOf (π : Proc N Φ C) (l : ℕ) (T : Segments.FlagTree Φ) (dep : C → ℕ) (lam0 : ℝ) :
    SD N Φ (C × List (SegRec N)) where
  hist := π.hist l
  μ := π.μ
  P := π.P
  x := fun g => xN π l g g
  y := fun g => yN π l g g
  S := fun g => sN π l g g
  n := fun g => nE π l g dep
  maj := fun i g => i < nE π l g dep ∧ lam0 ≤ T.sb (d0 π l g dep + i) g

theorem sdOf_ss {l : ℕ} {π₁ π₂ : Proc N Φ C} (hS : SameShift l π₁ π₂) (T : Segments.FlagTree Φ)
    (dep : C → ℕ) (lam0 : ℝ) : sdOf π₁ l T dep lam0 = sdOf π₂ l T dep lam0 := by
  have hh : π₁.hist l = π₂.hist l := Eq3_7.ss_hist hS
  have hI := hS.input
  have hJ : π₁.J = π₂.J := congrArg Params.J hS.params
  have hxI : π₁.x = π₂.x := congrArg Input.x hI
  have hyI : π₁.y = π₂.y := congrArg Input.y hI
  have hPI : π₁.P = π₂.P := congrArg Input.P hI
  have hSI : π₁.S = π₂.S := congrArg Input.S hI
  have hscI : π₁.sc = π₂.sc := congrArg Input.sc hI
  have hwcI : π₁.wc = π₂.wc := congrArg Input.wc hI
  have hcellI : π₁.cell = π₂.cell := congrArg Input.cell hI
  have hμI : π₁.μ = π₂.μ := congrArg Input.μ hI
  have hX : ∀ h, π₁.rootX l h = π₂.rootX l h := by
    intro h
    unfold Proc.rootX frac
    rw [hS.shx h, hJ]
  have e1 : (fun g => xN π₁ l g g) = (fun g => xN π₂ l g g) := by
    funext g; unfold xN; rw [hh, hX, hxI, hPI]
  have e2 : (fun g => yN π₁ l g g) = (fun g => yN π₂ l g g) := by
    funext g; unfold yN c0; rw [hh, hyI, hscI, hxI, hPI, hwcI]
  have e3 : (fun g => sN π₁ l g g) = (fun g => sN π₂ l g g) := by
    funext g; unfold sN c0; rw [hh, hSI, hscI, hwcI]
  have e4 : (fun g => nE π₁ l g dep) = (fun g => nE π₂ l g dep) := by
    funext g; unfold nE c0 Proc.cOf; rw [hh, hcellI, hSI]
  have e5 : (fun i g => i < nE π₁ l g dep ∧ lam0 ≤ T.sb (d0 π₁ l g dep + i) g) =
      (fun i g => i < nE π₂ l g dep ∧ lam0 ≤ T.sb (d0 π₂ l g dep + i) g) := by
    funext i g; unfold nE d0 c0 Proc.cOf; rw [hh, hcellI, hSI]
  unfold sdOf
  rw [hh, hμI, hPI, e1, e2, e3, e4, e5]

variable {α γ gg κx A Λ ε : ℝ} {r0 B : ℕ} {CB : ℝ} {K : ℕ}

/-- **`ℰ` of Proposition 3.1** at the start of segment `l+1`. -/
def Eset62 (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) (T : Segments.FlagTree Φ) (dep : C → ℕ)
    (lam0 : ℝ) : Proc N Φ C → ℕ → Φ → Prop :=
  fun π l g => (sdOf π l T dep lam0).Eg hP g

/-- **`𝒳(f)` of Proposition 3.1** at the start of segment `l+1`. -/
def Xset62 (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) (T : Segments.FlagTree Φ) (dep : C → ℕ)
    (lam0 : ℝ) : Proc N Φ C → ℕ → Φ → Finset ℕ :=
  fun π l g => (sdOf π l T dep lam0).Xg hP g

theorem Eset62_ss (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) (T : Segments.FlagTree Φ)
    (dep : C → ℕ) (lam0 : ℝ) (l : ℕ) (π₁ π₂ : Proc N Φ C) (hS : SameShift l π₁ π₂) :
    Eset62 hP T dep lam0 π₁ l = Eset62 hP T dep lam0 π₂ l := by
  funext g
  unfold Eset62
  rw [sdOf_ss hS]

theorem Xset62_ss (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) (T : Segments.FlagTree Φ)
    (dep : C → ℕ) (lam0 : ℝ) (l : ℕ) (π₁ π₂ : Proc N Φ C) (hS : SameShift l π₁ π₂) :
    Xset62 hP T dep lam0 π₁ l = Xset62 hP T dep lam0 π₂ l := by
  funext g
  unfold Xset62
  rw [sdOf_ss hS]

theorem Eset62_mass (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) (π : Proc N Φ C)
    (T : Segments.FlagTree Φ) (dep : C → ℕ) (lam0 : ℝ) (l : ℕ)
    (hy : ∀ g, (sdOf π l T dep lam0).Hy (π.hist l g) K) (hε : 0 ≤ ε) :
    ∑ g, π.μ g * (if Eset62 hP T dep lam0 π l g then (1 : ℝ) else 0) ≤ ε := by
  have := (sdOf π l T dep lam0).sum_Eg_le hP π.μ_pos hy hε
  have e : ∑ g, (sdOf π l T dep lam0).μ g = 1 := π.μ_sum
  rw [e, mul_one] at this
  exact this

theorem Xset62_mass (hP : P31Concl α γ gg κx A Λ ε r0 B CB K) (π : Proc N Φ C)
    (T : Segments.FlagTree Φ) (dep : C → ℕ) (lam0 : ℝ) (l : ℕ)
    (hy : ∀ g, (sdOf π l T dep lam0).Hy (π.hist l g) K) (hCB : 0 ≤ CB) :
    ∑ g, π.μ g * ((Xset62 hP T dep lam0 π l g).card : ℝ) ≤ CB := by
  have := (sdOf π l T dep lam0).sum_Xg_le hP π.μ_pos hy hCB
  have e : ∑ g, (sdOf π l T dep lam0).μ g = 1 := π.μ_sum
  rw [e, mul_one] at this
  exact this

end Prop6_2
end Halving
