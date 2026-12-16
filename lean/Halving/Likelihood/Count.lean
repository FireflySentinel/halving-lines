module

public import Halving.Likelihood.Separation

/-!
# §3.3: localisation to a prefix, expected numbers of exceptional positions, Markov

* `restr μ E` is `μ` restricted to `E`.  When `E` is determined by the coarsest partition (an
  angle prefix), conditional averages for `restr μ E` and `μ` agree on `E`, so the bounds
  `mass_sepExc_le` and `mass_ratioExc_le` hold inside each angle prefix
  (`mass_sepExc_restrict_le`, `mass_ratioExc_restrict_le`): "this maximal inequality can be used
  separately at every main angle prefix".  For Lemma 3.4 (ii) the bound is first proved inside one
  prefix `S_k` (`mass_ratioExc_restrict_vals_le`) and summed over the prefixes (`mass_ratioExc_le`).
* `sum_mass_le_count`: summing these over the positions of a segment (at most `K` per path).
* `markov_weight`: the Markov step turning a weighted count `≤ ε₃ W_* K` of bad positions into
  "all but `ε₄ K` good positions satisfy (3.13)" off a set of weight `(ε₃ / ε₄) W_*`.
* `card_goods_lt_le`: the first `B` physical positions of a segment contain at most `B` good
  positions.
* `same_cell`, `fine_cells_sep`: the paired points share the coarse cells `H, T` once
  `ε₀ 2^B > A + 4`; fine horizontal cells of width `≤ κ_x / 4` around points `κ_x` apart are
  `κ_x / 2` apart.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Halving.Likelihood

open Finset

variable {Ω : Type*} [Fintype Ω]

section Restrict

/-- `μ` restricted to `E`. -/
noncomputable def restr (μ : Ω → ℝ) (E : Ω → Prop) : Ω → ℝ := fun x => μ x * ind E x

theorem restr_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (E : Ω → Prop) (ω : Ω) :
    0 ≤ restr μ E ω :=
  mul_nonneg (hμ ω) (ind_nonneg E ω)

theorem mass_restr (μ : Ω → ℝ) (E F : Ω → Prop) :
    mass (restr μ E) F = mass μ (fun x => E x ∧ F x) := by
  unfold mass ex restr
  apply Finset.sum_congr rfl
  intro x _
  rw [ind_and]; ring

theorem mass_restr_univ (μ : Ω → ℝ) (E : Ω → Prop) :
    mass (restr μ E) (fun _ => True) = mass μ E := by
  rw [mass_restr]
  unfold mass
  apply ex_congr
  intro x
  by_cases h : E x
  · rw [ind_pos (E := fun x => E x ∧ True) ⟨h, trivial⟩, ind_pos h]
  · rw [ind_neg (E := fun x => E x ∧ True) (fun h' => h h'.1), ind_neg h]

theorem cavg_restr {β : Type*} (μ : Ω → ℝ) {G : Ω → β} {E : Ω → Prop} (hE : Meas G E)
    (f : Ω → ℝ) {ω : Ω} (hω : E ω) : cavg (restr μ E) G f ω = cavg μ G f ω := by
  have key : ∀ x, ind (fun y => G y = G ω) x * ind E x = ind (fun y => G y = G ω) x := by
    intro x
    by_cases h : G x = G ω
    · rw [ind_pos (E := fun y => G y = G ω) h, ind_pos (Eq.mpr (hE x ω h) hω), one_mul]
    · rw [ind_neg (E := fun y => G y = G ω) h, zero_mul]
  unfold cavg amass mass ex restr
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    show μ x * ind E x * (ind (fun y => G y = G ω) x * f x) =
      μ x * (ind (fun y => G y = G ω) x * f x)
    calc μ x * ind E x * (ind (fun y => G y = G ω) x * f x)
        = μ x * ((ind (fun y => G y = G ω) x * ind E x) * f x) := by ring
      _ = μ x * (ind (fun y => G y = G ω) x * f x) := by rw [key x]
  · apply Finset.sum_congr rfl
    intro x _
    show μ x * ind E x * ind (fun y => G y = G ω) x = μ x * ind (fun y => G y = G ω) x
    calc μ x * ind E x * ind (fun y => G y = G ω) x
        = μ x * (ind (fun y => G y = G ω) x * ind E x) := by ring
      _ = μ x * ind (fun y => G y = G ω) x := by rw [key x]

theorem mass_restr_congr {μ : Ω → ℝ} {E F F' : Ω → Prop} (h : ∀ ω, E ω → (F ω ↔ F' ω)) :
    mass (restr μ E) F = mass (restr μ E) F' := by
  unfold mass ex restr
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : E x
  · by_cases hF : F x
    · rw [ind_pos hF, ind_pos ((h x hx).1 hF)]
    · rw [ind_neg hF, ind_neg (fun h' => hF ((h x hx).2 h'))]
  · rw [ind_neg hx]; ring

/-- `mass_sepExc_le` inside an event `E` determined by the coarsest partition `g 0`. -/
theorem mass_sepExc_restrict_le {γ δ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (g : ℕ → Ω → γ) (hnest : ∀ j, Meas (g (j+1)) (g j)) (gF : Ω → δ) (N : ℕ)
    (hF : ∀ j ≤ N, Meas gF (g j)) (M : ℕ) (cand : Fin M → Ω → Prop) {α ω₀ : ℝ}
    (hα : 0 < α) (hω₀ : 0 ≤ ω₀) {E : Ω → Prop} (hE : Meas (g 0) E) :
    mass μ (fun ω => E ω ∧ SepExc μ g gF N M cand α ω₀ ω) ≤ M * (ω₀ / α) * mass μ E := by
  have hEj : ∀ j, Meas (g j) E := fun j => (meas_nest hnest (Nat.zero_le j)).trans hE
  have hEF : Meas gF E := (hF 0 (Nat.zero_le N)).trans hE
  rw [← mass_restr, ← mass_restr_univ μ E]
  have hcongr : mass (restr μ E) (SepExc μ g gF N M cand α ω₀) =
      mass (restr μ E) (SepExc (restr μ E) g gF N M cand α ω₀) := by
    apply mass_restr_congr
    intro ω hω
    have h1 : ∀ f, cavg (restr μ E) gF f ω = cavg μ gF f ω := fun f => cavg_restr μ hEF f hω
    have h2 : ∀ j f, cavg (restr μ E) (g j) f ω = cavg μ (g j) f ω :=
      fun j f => cavg_restr μ (hEj j) f hω
    simp only [SepExc, h1, h2]
  rw [hcongr]
  exact mass_sepExc_le (restr_nonneg hμ E) g hnest gF N hF M cand hα hω₀

theorem sum_mass_fiber_and {β : Type*} [DecidableEq β] (μ : Ω → ℝ) (G : Ω → β)
    (F : Ω → Prop) :
    ∑ a ∈ univ.image G, mass μ (fun ω => G ω = a ∧ F ω) = mass μ F := by
  unfold mass ex
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single (G ω)]
  · by_cases h : F ω
    · rw [ind_pos (E := fun x => G x = G ω ∧ F x) ⟨rfl, h⟩, ind_pos h]
    · rw [ind_neg (E := fun x => G x = G ω ∧ F x) (fun h' => h h'.2), ind_neg h]
  · intro b _ hb
    exact ind_neg (E := fun x => G x = b ∧ F x) (fun h' => hb h'.1.symm)
  · intro h
    exact absurd (Finset.mem_image_of_mem G (Finset.mem_univ ω)) h

/-- Lemma 3.4 (ii) inside an event `E` determined by the coarsest partition `g 0` (a prefix `S_k`),
on which `s = S_i` takes at most `2^B` values. -/
theorem mass_ratioExc_restrict_vals_le {γ δ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (s : Ω → κ) (g : ℕ → Ω → γ) (hnest : ∀ j, Meas (g (j+1)) (g j)) (gF : Ω → δ) (N : ℕ)
    (hF : ∀ j ≤ N, Meas gF (g j)) (B : ℕ) (T : Finset κ) (hT : T.card ≤ 2 ^ B) (u : ℝ)
    {E : Ω → Prop} (hE : Meas (g 0) E) (hvals : ∀ x, E x → μ x ≠ 0 → s x ∈ T) :
    mass μ (fun ω => E ω ∧ RatioExc μ s g gF N u ω) ≤ ratioBound B u * mass μ E := by
  have hEj : ∀ j, Meas (g j) E := fun j => (meas_nest hnest (Nat.zero_le j)).trans hE
  have hEF : Meas gF E := (hF 0 (Nat.zero_le N)).trans hE
  rw [← mass_restr, ← mass_restr_univ μ E]
  have hcongr : mass (restr μ E) (RatioExc μ s g gF N u) =
      mass (restr μ E) (RatioExc (restr μ E) s g gF N u) := by
    apply mass_restr_congr
    intro ω hω
    have h1 : ∀ f, cavg (restr μ E) gF f ω = cavg μ gF f ω := fun f => cavg_restr μ hEF f hω
    have h2 : ∀ j f, cavg (restr μ E) (g j) f ω = cavg μ (g j) f ω :=
      fun j f => cavg_restr μ (hEj j) f hω
    simp only [RatioExc, pv, h1, h2]
  rw [hcongr]
  refine mass_ratioExc_le_of_vals (restr_nonneg hμ E) s g hnest gF N hF B T hT ?_ u
  intro x hx
  have hEx : E x := by
    by_contra hn
    apply hx
    simp [restr, ind_neg hn]
  exact hvals x hEx (fun h0 => hx (by simp [restr, h0]))

/-- Lemma 3.4 (ii) inside an event `E` determined by `g 0`, when within every `g 0`-atom (a prefix
`S_k`) `s = S_i` takes at most `2^B` values: sum the previous bound over the atoms. -/
theorem mass_ratioExc_restrict_le {γ δ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (s : Ω → κ) (g : ℕ → Ω → γ) (hnest : ∀ j, Meas (g (j+1)) (g j)) (gF : Ω → δ) (N : ℕ)
    (hF : ∀ j ≤ N, Meas gF (g j)) (B : ℕ)
    (hvals : ∀ ω, ∃ T : Finset κ, T.card ≤ 2 ^ B ∧ ∀ x, g 0 x = g 0 ω → μ x ≠ 0 → s x ∈ T)
    (u : ℝ) {E : Ω → Prop} (hE : Meas (g 0) E) :
    mass μ (fun ω => E ω ∧ RatioExc μ s g gF N u ω) ≤ ratioBound B u * mass μ E := by
  classical
  rw [← sum_mass_fiber_and μ (g 0) (fun ω => E ω ∧ RatioExc μ s g gF N u ω),
    ← sum_mass_fiber_and μ (g 0) E, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨ω₀, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨T, hT, hTv⟩ := hvals ω₀
  have hEa : Meas (g 0) (fun ω => g 0 ω = g 0 ω₀ ∧ E ω) := by
    intro ω ω' e
    have h := hE ω ω' e
    dsimp only
    rw [e, h]
  have := mass_ratioExc_restrict_vals_le hμ s g hnest gF N hF B T hT u hEa
    (fun x hx hμx => hTv x hx.1 hμx)
  calc mass μ (fun ω => g 0 ω = g 0 ω₀ ∧ E ω ∧ RatioExc μ s g gF N u ω)
      = mass μ (fun ω => (g 0 ω = g 0 ω₀ ∧ E ω) ∧ RatioExc μ s g gF N u ω) := by
        simp only [and_assoc]
    _ ≤ _ := this

/-- Lemma 3.4 (ii) for one pair `(k, i)`: the mass of `RatioExc` is at most `2^{-u} (1 + B ln 2)` times
the total, when within every `g 0`-atom `s = S_i` takes at most `2^B` values. -/
theorem mass_ratioExc_le {γ δ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (s : Ω → κ)
    (g : ℕ → Ω → γ) (hnest : ∀ j, Meas (g (j+1)) (g j)) (gF : Ω → δ) (N : ℕ)
    (hF : ∀ j ≤ N, Meas gF (g j)) (B : ℕ)
    (hvals : ∀ ω, ∃ T : Finset κ, T.card ≤ 2 ^ B ∧ ∀ x, g 0 x = g 0 ω → μ x ≠ 0 → s x ∈ T)
    (u : ℝ) :
    mass μ (RatioExc μ s g gF N u) ≤ ratioBound B u * mass μ (fun _ => True) := by
  have h := mass_ratioExc_restrict_le hμ s g hnest gF N hF B hvals u (E := fun _ => True)
    (fun _ _ _ => rfl)
  simpa only [true_and] using h

end Restrict

section Counting

open Classical in
/-- Expected number of exceptional positions: positions `i ∈ I` with events `Pos i` (the path has
position `i`) and `Exc i`; if `μ(Pos i ∧ Exc i) ≤ b μ(Pos i)` and every sample has at most `K`
positions, the expected number of exceptional positions is at most `b K`. -/
theorem sum_mass_le_count {ι : Type*} (I : Finset ι) {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (Pos Exc : ι → Ω → Prop) {b K : ℝ} (hb : 0 ≤ b)
    (hloc : ∀ i ∈ I, mass μ (fun ω => Pos i ω ∧ Exc i ω) ≤ b * mass μ (Pos i))
    (hK : ∀ ω, ((I.filter (fun i => Pos i ω)).card : ℝ) ≤ K) :
    ∑ i ∈ I, mass μ (fun ω => Pos i ω ∧ Exc i ω) ≤ b * K * mass μ (fun _ => True) := by
  have hcount : ∀ ω, ∑ i ∈ I, ind (Pos i) ω = ((I.filter (fun i => Pos i ω)).card : ℝ) := by
    intro ω
    simp only [ind]
    rw [Finset.sum_boole]
  calc ∑ i ∈ I, mass μ (fun ω => Pos i ω ∧ Exc i ω) ≤ ∑ i ∈ I, b * mass μ (Pos i) :=
        Finset.sum_le_sum hloc
    _ = b * ex μ (fun ω => ∑ i ∈ I, ind (Pos i) ω) := by
        rw [← Finset.mul_sum, ex_sum]; rfl
    _ ≤ b * ex μ (fun ω => K * ind (fun _ => True) ω) := by
        apply mul_le_mul_of_nonneg_left _ hb
        apply ex_mono hμ
        intro ω
        rw [hcount, ind_pos (E := fun _ => True) trivial, mul_one]
        exact hK ω
    _ = b * K * mass μ (fun _ => True) := by
        rw [ex_const_mul]; unfold mass; ring

open Classical in
/-- The Markov step: if `∑ w · bad ≤ A` then the weight of the samples with more than `θ` bad
positions is at most `A / θ`. -/
theorem markov_weight {X : Type*} (S : Finset X) (w bad : X → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hbad : ∀ x ∈ S, 0 ≤ bad x) {A θ : ℝ} (hθ : 0 < θ)
    (htot : ∑ x ∈ S, w x * bad x ≤ A) :
    ∑ x ∈ S.filter (fun x => θ < bad x), w x ≤ A / θ := by
  rw [le_div_iff₀ hθ, Finset.sum_mul]
  calc ∑ x ∈ S.filter (fun x => θ < bad x), w x * θ
      ≤ ∑ x ∈ S.filter (fun x => θ < bad x), w x * bad x := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Finset.mem_filter] at hx
        exact mul_le_mul_of_nonneg_left hx.2.le (hw x hx.1)
    _ ≤ ∑ x ∈ S, w x * bad x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x hx _ => mul_nonneg (hw x hx) (hbad x hx))
    _ ≤ A := htot

/-- The first `B` physical positions contain at most `B` good positions. -/
theorem card_goods_lt_le (goods : Finset ℕ) (B : ℕ) :
    (goods.filter (fun t => t < B)).card ≤ B := by
  calc (goods.filter (fun t => t < B)).card ≤ (range B).card := by
        apply Finset.card_le_card
        intro t ht
        rw [Finset.mem_filter] at ht
        exact Finset.mem_range.2 ht.2
    _ = B := Finset.card_range B

end Counting

section Intervals

/-- A point at distance at least `δ` from both ends of `[a, b]`, and another within `d < δ` of
it: the second point is inside `(a, b)`.  With `δ = ε₀ 2^B` and `d = A + 3` (the paired points
differ by at most `A + 3` in `z` and in `w`), `ε₀ 2^B > A + 4` puts the two points in the same
`H` and the same `T`. -/
theorem same_cell {a b x x' δ d : ℝ} (hx1 : a + δ ≤ x) (hx2 : x + δ ≤ b)
    (hd : |x' - x| ≤ d) (hdδ : d < δ) : a < x' ∧ x' < b := by
  have h := abs_le.mp hd
  constructor <;> linarith [h.1, h.2]

/-- Fine cells of width `w ≤ κ / 4` containing two points at distance at least `κ` are at
distance at least `κ / 2` (any two of their points are). -/
theorem fine_cells_sep {b₁ b₂ c₁ c₂ w κ y₁ y₂ : ℝ}
    (h₁ : c₁ ≤ b₁ ∧ b₁ ≤ c₁ + w) (h₂ : c₂ ≤ b₂ ∧ b₂ ≤ c₂ + w)
    (hy₁ : c₁ ≤ y₁ ∧ y₁ ≤ c₁ + w) (hy₂ : c₂ ≤ y₂ ∧ y₂ ≤ c₂ + w)
    (hsep : κ ≤ |b₁ - b₂|) (hw : w ≤ κ / 4) : κ / 2 ≤ |y₁ - y₂| := by
  have e1 : |b₁ - y₁| ≤ w := abs_le.mpr ⟨by linarith, by linarith⟩
  have e2 : |y₂ - b₂| ≤ w := abs_le.mpr ⟨by linarith, by linarith⟩
  have t1 : |b₁ - b₂| ≤ |b₁ - y₁| + |y₁ - b₂| := abs_sub_le b₁ y₁ b₂
  have t2 : |y₁ - b₂| ≤ |y₁ - y₂| + |y₂ - b₂| := abs_sub_le y₁ y₂ b₂
  linarith

/-- The second point is in the cell at distance at least `δ - d` from both ends.  With `δ = ε₀ 2^B`
and `d = A + 3` this gives the hypothesis of Lemma 3.2 (sample in `H`, `T` at distance
from the endpoints) for the end of the second flag, with `ε₀ 2^B - (A + 3)` in place of `ε₀ 2^B`. -/
theorem same_cell_interior {a b x x' δ d : ℝ} (hx1 : a + δ ≤ x) (hx2 : x + δ ≤ b)
    (hd : |x' - x| ≤ d) : a + (δ - d) ≤ x' ∧ x' + (δ - d) ≤ b := by
  have h := abs_le.mp hd
  constructor <;> linarith [h.1, h.2]

/-- The first exclusion in the proof of Proposition 6.2.  The point `xP` of the original flag is at distance at least
`κ_x ℓ` from the line `x = x_j + ℓ/2` (`ℓ = 2^{-j}` the width of `X_j`) separating the two horizontal
children of the parent cell, and the point `xQ` of the second flag lies in the other child.  Then
in the coordinate `b' = (x - x_j)/ℓ = 2^j (x - x_j)` of (3.6) the two points are at distance at least
`κ_x`. -/
theorem pair_sep_of_discard {xP xQ xj ℓ κ : ℝ} (hℓ : 0 < ℓ)
    (hfar : κ * ℓ ≤ |xP - (xj + ℓ / 2)|)
    (hother : (xP < xj + ℓ / 2 ∧ xj + ℓ / 2 ≤ xQ) ∨ (xQ < xj + ℓ / 2 ∧ xj + ℓ / 2 ≤ xP)) :
    κ ≤ |(xP - xj) / ℓ - (xQ - xj) / ℓ| := by
  rw [← sub_div, abs_div, abs_of_pos hℓ, le_div_iff₀ hℓ,
    show xP - xj - (xQ - xj) = xP - xQ by ring]
  rcases hother with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_neg (by linarith : xP - (xj + ℓ / 2) < 0)] at hfar
    rw [abs_of_neg (by linarith : xP - xQ < 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ xP - (xj + ℓ / 2))] at hfar
    rw [abs_of_pos (by linarith : 0 < xP - xQ)]
    linarith

/-- With the first exclusion in the proof of Proposition 6.2 and `2^{1-r} ≤ κ_x / 2` (`wr = 2^{-r}` the relative width of
`X_{j+r}` in the coordinate `b'`), the fine horizontal cells of the two points of a pair are at
distance at least `κ_x / 2`: any point of the first and any point of the second are.  This is the
`κ_0 = κ_x / 2` of Lemma 3.2. -/
theorem fine_cells_sep_of_discard {xP xQ xj ℓ κ c₁ c₂ wr y₁ y₂ : ℝ} (hℓ : 0 < ℓ)
    (hfar : κ * ℓ ≤ |xP - (xj + ℓ / 2)|)
    (hother : (xP < xj + ℓ / 2 ∧ xj + ℓ / 2 ≤ xQ) ∨ (xQ < xj + ℓ / 2 ∧ xj + ℓ / 2 ≤ xP))
    (h₁ : c₁ ≤ (xP - xj) / ℓ ∧ (xP - xj) / ℓ ≤ c₁ + wr)
    (h₂ : c₂ ≤ (xQ - xj) / ℓ ∧ (xQ - xj) / ℓ ≤ c₂ + wr)
    (hy₁ : c₁ ≤ y₁ ∧ y₁ ≤ c₁ + wr) (hy₂ : c₂ ≤ y₂ ∧ y₂ ≤ c₂ + wr)
    (hr : 2 * wr ≤ κ / 2) : κ / 2 ≤ |y₁ - y₂| :=
  fine_cells_sep h₁ h₂ hy₁ hy₂ (pair_sep_of_discard hℓ hfar hother) (by linarith)

end Intervals

end Halving.Likelihood
