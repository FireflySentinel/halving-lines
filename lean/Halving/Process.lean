module

public import Halving.Flags
public import Halving.Marks.Lemma5_2
public import Halving.Rectangles

/-!
# The process of §6.1 for fixed random choices

The process is defined over an abstract input `Proc` (points with
coordinates, flags with masses, points and slopes, the end angle cells of the segments, the
selection of segments, the local mass `r`, the parameters, and the random choices `θ`), to be
instantiated with the objects of a tree model (`Halving/Process/TreeInput.lean`).

* Records (`SegRec`): every segment records its strip `v`, the selection bit, a label (regular
  leaf with its depth and the cell `V` of `b₀` further levels; leaf of information `> CD` with
  the centre and the flag; heavy singleton), the spatial set `U` of the segment (strip, cut by `V`
  for a regular leaf) and the horizontal cell afterwards.  The spatial set `U` of §6.1 after `l`
  segments is `Usp` of the records (intersection of strips and small rectangles).
* `stepRec` computes the record of segment `l+1` from the history, the point and the new end
  cell (strip of height `A ρ |c|` in `y - s_c x`; for a selected segment the conditional
  distribution `σ_e` of `P` given the history atom, the end cell, the strip and the selection,
  the shifted dyadic tree `Rectangles.dyadicTree` in `(x, y - s_c x)` with root of width `2ρ` and
  height `2Aρ|c|` and margins `frac · (half side)` from `θ l h`, the scale `D = D_h` from
  `θ l h`).  The random choices `θ l h` depend only on the segment index and the history, so the
  horizontal grid of a segment is shared by all end cells, strips, selection outcomes and scales.
* `RecF`, `rule` (`Rectangles.RecRule`), `model` (`Rectangles.SegModel`, observations
  `obs (3l) = history`, `obs (3l+1)` adds the end cell, `obs (3l+2)` adds the strip), `rdata`
  (`Rectangles.SegModel.RData` with `rr = r(I_l,U_l), r(I_{l+1},U_l), r(I_{l+1},U_l ∩ strip),
  r(I_{l+1},U_{l+1})`, `U_l = Usp`), under (5.1), (5.4), (5.3) in the forms `R_eq5_1`, `R_eq5_4`, `R_eq5_3`.
* The final atom for `Rectangles.SegModel.path_end`: `obs_final` (hatom), `rEnd`, `rEnd_rf` (hrf),
  `rEnd_eq5_2` (h11 from (5.2) for events, `R_eq5_2`).
* Objects of a selected segment for Lemma 5.3, §6.4, §3.2, §6.3: `atom`, `treeOf`, `sigmaE_eq` (`σ_e` is the
  conditional law of `P` on the atom), `leafDepth`, `leafMass`, `Regular`, `Over`,
  `HeavySingle`, `Xidx`, `Xcell`, `uInfo` ((5.5)).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Classical

namespace Halving
namespace Process

open Finset

/-! ## Records -/

/-- The label of a segment after its strip. -/
inductive Lab (N : ℕ) where
  /-- not selected, or no refinement -/
  | none : Lab N
  /-- a regular leaf: its depth `j` and the cell `V` of depth `j + b₀` containing `P` -/
  | leaf (j : ℕ) (V : ℤ × ℤ) : Lab N
  /-- a leaf of information larger than `CD`: the centre selected by its parent, and whether `P`
  is farther than `κ` times the sides from both midlines of the parent -/
  | heavy (ctr : Fin N) (far : Bool) : Lab N
  /-- a heavy singleton -/
  | single : Lab N

/-- The record of one segment. -/
structure SegRec (N : ℕ) where
  /-- the strip -/
  v : ℤ
  /-- the segment is selected -/
  sel : Bool
  /-- the label -/
  lab : Lab N
  /-- the spatial set of the segment: the strip, cut by the small rectangle for a regular leaf -/
  U : Finset (Fin N)
  /-- the horizontal cell (left end, width) after the segment -/
  X : ℝ × ℝ

instance (N : ℕ) : DecidableEq (SegRec N) := Classical.decEq _

/-- The horizontal cell after the records: that of the last record, initially `[0,1)`. -/
def hcell {N : ℕ} (rs : List (SegRec N)) : ℝ × ℝ :=
  match rs.getLast? with
  | some r => r.X
  | none => (0, 1)

@[simp] theorem hcell_nil {N : ℕ} : hcell ([] : List (SegRec N)) = (0, 1) := rfl

@[simp] theorem hcell_concat {N : ℕ} (rs : List (SegRec N)) (r : SegRec N) :
    hcell (rs ++ [r]) = r.X := by
  simp [hcell]

/-- The spatial set `U` of §6.1 after the records (intersection of strips and small rectangles). -/
def Usp {N : ℕ} : List (SegRec N) → Finset (Fin N)
  | [] => univ
  | r :: rs => r.U ∩ Usp rs

@[simp] theorem Usp_nil {N : ℕ} : Usp ([] : List (SegRec N)) = univ := rfl

theorem Usp_concat {N : ℕ} (rs : List (SegRec N)) (r : SegRec N) :
    Usp (rs ++ [r]) = Usp rs ∩ r.U := by
  induction rs with
  | nil => simp [Usp]
  | cons a rs ih => simp only [List.cons_append, Usp, ih, inter_assoc]

/-- Left end of the horizontal cell of a history. -/
def hx0 {N : ℕ} {C : Type} (h : C × List (SegRec N)) : ℝ := (hcell h.2).1
/-- Width `ρ` of the horizontal cell of a history. -/
def hρ {N : ℕ} {C : Type} (h : C × List (SegRec N)) : ℝ := (hcell h.2).2
/-- Width `2ρ` of the root rectangle. -/
def rootW {N : ℕ} {C : Type} (h : C × List (SegRec N)) : ℝ := 2 * hρ h

/-- The fraction `a / 2^J ∈ [0,1)` of a discrete shift. -/
def frac (J : ℕ) (a : Fin (2 ^ J)) : ℝ := ((a : ℕ) : ℝ) / 2 ^ J

theorem frac_nonneg (J : ℕ) (a : Fin (2 ^ J)) : 0 ≤ frac J a := by unfold frac; positivity

theorem frac_lt_one (J : ℕ) (a : Fin (2 ^ J)) : frac J a < 1 := by
  unfold frac
  rw [div_lt_one (by positivity)]
  exact_mod_cast a.isLt

theorem floor_cell_iff {u o w : ℝ} (k : ℕ) (hw : 0 < w) (a : ℤ) :
    ⌊(2 : ℝ) ^ k * (u - o) / w⌋ = a ↔
      u ∈ Set.Ico (o + (a : ℝ) * (w / 2 ^ k)) (o + ((a : ℝ) + 1) * (w / 2 ^ k)) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have ht : 0 < w / 2 ^ k := div_pos hw h2
  have e : (2 : ℝ) ^ k * (u - o) / w = (u - o) / (w / 2 ^ k) := by
    rw [div_div_eq_mul_div]; ring
  rw [Int.floor_eq_iff, e, le_div_iff₀ ht, div_lt_iff₀ ht, Set.mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ## The hypotheses on the local mass -/

section RHyp

variable {N : ℕ}

/-- (5.1) (Lemma 5.1; `Flags.lemma5_1_eq5_1`). -/
def R_eq5_1 (r : Set ℝ → Finset (Fin N) → ℝ) (q Cq : ℝ) : Prop :=
  ∀ (U : Finset (Fin N)) (I : Set ℝ), I.OrdConnected → ∀ (ι : Type) [Fintype ι]
    (J : ι → Set ℝ), (∀ i, (J i).OrdConnected) → (∀ i, J i ⊆ I) →
    (Pairwise fun i i' => Disjoint (J i) (J i')) → ∑ i, r (J i) U ^ q ≤ Cq * r I U ^ q

/-- (5.4) (`Marks.Chain.chains_eq5_4`). -/
def R_eq5_4 (x y : Fin N → ℝ) (r : Set ℝ → Finset (Fin N) → ℝ) (Cv : ℝ) : Prop :=
  ∀ (I : Set ℝ), I.OrdConnected → ∀ (sI θ : ℝ), (∀ s ∈ I, sI ≤ s ∧ s ≤ sI + θ) →
    ∀ (U : Finset (Fin N)) (x0 ρ : ℝ), (∀ P ∈ U, x0 ≤ x P ∧ x P ≤ x0 + ρ) → ∀ A : ℝ, 1 ≤ A →
    0 < θ * ρ → ∀ (c0 : ℝ) (K : Finset ℤ),
      ∑ k ∈ K, r I (U.filter fun P => y P - sI * x P ∈
          Set.Ico (c0 + (k : ℝ) * (A * θ * ρ)) (c0 + ((k : ℝ) + 1) * (A * θ * ρ))) ≤
        Cv * r I U

/-- The consequence `r(I, U ∩ Q) ≤ C₈ r(I, U)` of (5.3) for sheared rectangles `Q`
(`Marks.Chain.chains_eq5_3`). -/
def R_eq5_3 (x y : Fin N → ℝ) (r : Set ℝ → Finset (Fin N) → ℝ) (C8 : ℝ) : Prop :=
  ∀ (I : Set ℝ), I.OrdConnected → ∀ (sI θ : ℝ), (∀ s ∈ I, sI ≤ s ∧ s ≤ sI + θ) →
    ∀ (U : Finset (Fin N)) (X Y : Set ℝ), X.OrdConnected → Y.OrdConnected →
      r I (U.filter fun P => x P ∈ X ∧ y P - sI * x P ∈ Y) ≤ C8 * r I U

end RHyp

/-! ## The input -/

/-- The input of the process: points, flags, end angle cells, selection, local mass. -/
structure Input (N : ℕ) (Φ : Type) [Fintype Φ] (C : Type) where
  /-- coordinates of the points -/
  x : Fin N → ℝ
  y : Fin N → ℝ
  xy_inj : Function.Injective fun p => (x p, y p)
  /-- flag probability -/
  μ : Φ → ℝ
  μ_pos : ∀ f, 0 < μ f
  μ_sum : ∑ f, μ f = 1
  /-- point and slope of a flag -/
  P : Φ → Fin N
  S : Φ → ℝ
  /-- the end angle cell after `l` segments, its parent -/
  cell : ℕ → ℝ → C
  parent : ℕ → C → C
  cell_parent : ∀ l s, cell l s = parent l (cell (l + 1) s)
  cell_zero : ∀ s s', cell 0 s = cell 0 s'
  /-- left end and width of an angle cell -/
  sc : C → ℝ
  wc : C → ℝ
  /-- segment `l+1` is selected (§4.3), as a function of the point and the new end cell -/
  sel : ℕ → Fin N → C → Bool
  /-- the local mass of §5 -/
  r : Set ℝ → Finset (Fin N) → ℝ

/-- The parameters. -/
structure Params where
  /-- aspect ratio -/
  A : ℝ
  /-- the constant `C > 4` -/
  Cc : ℝ
  b0 : ℕ
  /-- `D_h = δK 2^{-h}` -/
  δK : ℝ
  nR : ℕ
  /-- precision of the discrete shifts -/
  J : ℕ
  κ : ℝ

/-- The input, the parameters and the random choices: for every segment index and history, a
horizontal and a vertical shift (in units of `2^{-J}` of the half sides of the root) and a
scale index. -/
structure Proc (N : ℕ) (Φ : Type) [Fintype Φ] (C : Type) extends Input N Φ C, Params where
  θ : ℕ → C × List (SegRec N) → Fin (2 ^ J) × Fin (2 ^ J) × Fin nR

namespace Proc

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (π : Proc N Φ C)

/-! ### Geometry -/

/-- The slope interval of an angle cell. -/
def Icell (c : C) : Set ℝ := Set.Ico (π.sc c) (π.sc c + π.wc c)

/-- The sheared coordinate `y - s_c x`. -/
def sy (c : C) (p : Fin N) : ℝ := π.y p - π.sc c * π.x p

/-- The strip height `A ρ |c|`. -/
def sh (ρ : ℝ) (c : C) : ℝ := π.A * π.wc c * ρ

/-- The strip of a point. -/
def vIdx (ρ : ℝ) (c : C) (p : Fin N) : ℤ := ⌊π.sy c p / π.sh ρ c⌋

/-- The points of strip `v`. -/
def strip (ρ : ℝ) (c : C) (v : ℤ) : Finset (Fin N) :=
  univ.filter fun p => π.sy c p ∈ Set.Ico ((v : ℝ) * π.sh ρ c) (((v : ℝ) + 1) * π.sh ρ c)

theorem mem_strip {ρ : ℝ} {c : C} {v : ℤ} {p : Fin N} :
    p ∈ π.strip ρ c v ↔ (v : ℝ) * π.sh ρ c ≤ π.sy c p ∧ π.sy c p < ((v : ℝ) + 1) * π.sh ρ c := by
  simp [strip]

theorem vIdx_eq_iff {ρ : ℝ} {c : C} (hH : 0 < π.sh ρ c) (p : Fin N) (v : ℤ) :
    π.vIdx ρ c p = v ↔ p ∈ π.strip ρ c v := by
  rw [mem_strip, vIdx, Int.floor_eq_iff, le_div_iff₀ hH, div_lt_iff₀ hH]

theorem mem_strip_self {ρ : ℝ} {c : C} (hH : 0 < π.sh ρ c) (p : Fin N) :
    p ∈ π.strip ρ c (π.vIdx ρ c p) := (π.vIdx_eq_iff hH p _).1 rfl

theorem inter_strip_eq (U : Finset (Fin N)) (ρ : ℝ) (c : C) (v : ℤ) :
    U ∩ π.strip ρ c v = U.filter fun P => π.y P - π.sc c * π.x P ∈
      Set.Ico (0 + (v : ℝ) * (π.A * π.wc c * ρ)) (0 + ((v : ℝ) + 1) * (π.A * π.wc c * ρ)) := by
  ext P
  rw [mem_inter, mem_filter, mem_strip]
  simp only [sy, sh, zero_add, Set.mem_Ico]

/-- Left end of the root rectangle. -/
def rootX (l : ℕ) (h : C × List (SegRec N)) : ℝ := hx0 h - frac π.J (π.θ l h).1 * hρ h

/-- Lower end (sheared) of the root rectangle. -/
def rootY (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) : ℝ :=
  (v : ℝ) * π.sh (hρ h) c - frac π.J (π.θ l h).2.1 * π.sh (hρ h) c

/-- Height `2 A ρ |c|` of the root rectangle. -/
def rootH (h : C × List (SegRec N)) (c : C) : ℝ := 2 * π.sh (hρ h) c

/-- The scale `D = D_h` of the segment. -/
def scale (l : ℕ) (h : C × List (SegRec N)) : ℝ := Rectangles.Dh π.δK ((π.θ l h).2.2 : ℕ)

/-- The depth-`j` cell of a point in the shifted dyadic tree of the segment. -/
def cellAt (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (j : ℕ) (p : Fin N) : ℤ × ℤ :=
  Rectangles.dyadicCell (π.sc c) (π.rootX l h) (π.rootY l h c v) (rootW h) (π.rootH h c) j
    (π.x p, π.y p)

/-- Horizontal interval of the depth-`k` cells with horizontal index `a`. -/
def VX (l : ℕ) (h : C × List (SegRec N)) (k : ℕ) (a : ℤ) : Set ℝ :=
  Set.Ico (π.rootX l h + (a : ℝ) * (rootW h / 2 ^ k))
    (π.rootX l h + ((a : ℝ) + 1) * (rootW h / 2 ^ k))

/-- Vertical (sheared) interval of the depth-`k` cells with vertical index `b`. -/
def VY (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (k : ℕ) (b : ℤ) : Set ℝ :=
  Set.Ico (π.rootY l h c v + (b : ℝ) * (π.rootH h c / 2 ^ k))
    (π.rootY l h c v + ((b : ℝ) + 1) * (π.rootH h c / 2 ^ k))

theorem cellAt_eq_iff {l : ℕ} {h : C × List (SegRec N)} {c : C} {v : ℤ} (hW : 0 < rootW h)
    (hH : 0 < π.rootH h c) (k : ℕ) (p : Fin N) (V : ℤ × ℤ) :
    π.cellAt l h c v k p = V ↔
      π.x p ∈ π.VX l h k V.1 ∧ π.y p - π.sc c * π.x p ∈ π.VY l h c v k V.2 := by
  simp only [cellAt, Rectangles.dyadicCell, Prod.ext_iff, VX, VY]
  rw [floor_cell_iff k hW, floor_cell_iff k hH]

/-! ### The conditional distribution and the tree of a selected segment -/

/-- The history after `l` segments, computed with a given record function. -/
def histW (prev : Fin N → C → List (SegRec N)) (l : ℕ) (g : Φ) : C × List (SegRec N) :=
  (π.cell l (π.S g), prev (π.P g) (π.cell l (π.S g)))

/-- The atom given which `σ_e` is defined: history `h`, end cell `c`, strip `v`, selected. -/
def atomW (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) : Finset Φ :=
  univ.filter fun g => π.histW prev l g = h ∧ π.cell (l + 1) (π.S g) = c ∧
    π.vIdx (hρ h) c (π.P g) = v ∧ π.sel (l + 1) (π.P g) c = true

/-- The points in the root rectangle: spatial set, strip and horizontal cell. -/
def locSet (h : C × List (SegRec N)) (c : C) (v : ℤ) : Finset (Fin N) :=
  (Usp h.2 ∩ π.strip (hρ h) c v).filter fun p => hx0 h ≤ π.x p ∧ π.x p < hx0 h + hρ h

theorem mem_locSet {h : C × List (SegRec N)} {c : C} {v : ℤ} {p : Fin N} :
    p ∈ π.locSet h c v ↔
      p ∈ Usp h.2 ∧ p ∈ π.strip (hρ h) c v ∧ hx0 h ≤ π.x p ∧ π.x p < hx0 h + hρ h := by
  simp only [locSet, mem_filter, mem_inter, and_assoc]

/-- Mass of the atom on a point. -/
def σraw (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) : ℝ :=
  ∑ g ∈ (π.atomW prev l h c v).filter (fun g => π.P g = p), π.μ g

/-- Mass of the atom on the root points. -/
def σZ (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) : ℝ :=
  ∑ p ∈ π.locSet h c v, π.σraw prev l h c v p

/-- `σ_e` on the root points (normalized; uniform if the atom has no mass there). -/
def σloc (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (q : {p // p ∈ π.locSet h c v}) : ℝ :=
  if 0 < π.σZ prev l h c v then π.σraw prev l h c v q.1 / π.σZ prev l h c v
  else 1 / (π.locSet h c v).card

theorem σraw_nonneg (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N))
    (c : C) (v : ℤ) (p : Fin N) : 0 ≤ π.σraw prev l h c v p :=
  sum_nonneg fun g _ => (π.μ_pos g).le

theorem σloc_nonneg (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N))
    (c : C) (v : ℤ) (q : {p // p ∈ π.locSet h c v}) :
    0 ≤ π.σloc prev l h c v q := by
  unfold σloc
  split_ifs with h1
  · exact div_nonneg (π.σraw_nonneg prev l h c v _) h1.le
  · positivity

theorem σloc_sum (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N))
    (c : C) (v : ℤ) {p₀ : Fin N} (hp : p₀ ∈ π.locSet h c v) :
    ∑ q, π.σloc prev l h c v q = 1 := by
  unfold σloc
  by_cases hZ : 0 < π.σZ prev l h c v
  · simp only [if_pos hZ]
    rw [← sum_div, div_eq_one_iff_eq hZ.ne']
    exact Finset.sum_coe_sort (π.locSet h c v) (π.σraw prev l h c v)
  · simp only [if_neg hZ]
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hc : (0 : ℝ) < (π.locSet h c v).card := by exact_mod_cast card_pos.2 ⟨p₀, hp⟩
    rw [mul_one_div_cancel hc.ne']

/-- The root point `p` is admissible: in the root set, positive widths. -/
def Good (h : C × List (SegRec N)) (c : C) (v : ℤ) (p : Fin N) : Prop :=
  p ∈ π.locSet h c v ∧ 0 < hρ h ∧ 0 < π.sh (hρ h) c

theorem rootW_pos {h : C × List (SegRec N)} {c : C} {v : ℤ} {p : Fin N} (hg : π.Good h c v p) :
    0 < rootW h := by
  unfold rootW; linarith [hg.2.1]

theorem rootH_pos {h : C × List (SegRec N)} {c : C} {v : ℤ} {p : Fin N} (hg : π.Good h c v p) :
    0 < π.rootH h c := by
  unfold rootH; linarith [hg.2.2]

theorem hroot (l : ℕ) {h : C × List (SegRec N)} {c : C} {v : ℤ} {p : Fin N}
    (hg : π.Good h c v p) (q : {q // q ∈ π.locSet h c v}) :
    0 ≤ π.x q.1 - π.rootX l h ∧ π.x q.1 - π.rootX l h < rootW h ∧
      0 ≤ (π.y q.1 - π.sc c * π.x q.1) - π.rootY l h c v ∧
      (π.y q.1 - π.sc c * π.x q.1) - π.rootY l h c v < π.rootH h c := by
  obtain ⟨-, hρ0, hH0⟩ := hg
  obtain ⟨-, hs, hx1, hx2⟩ := π.mem_locSet.1 q.2
  rw [mem_strip] at hs
  obtain ⟨hs1, hs2⟩ := hs
  have f1 := frac_nonneg π.J (π.θ l h).1
  have f2 := frac_lt_one π.J (π.θ l h).1
  have f3 := frac_nonneg π.J (π.θ l h).2.1
  have f4 := frac_lt_one π.J (π.θ l h).2.1
  unfold sy at hs1 hs2
  unfold rootX rootY rootW rootH
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The shifted dyadic tree of a selected segment (`Rectangles.dyadicTree`), with `σ_e`. -/
def tree (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) : Rectangles.Tree {q // q ∈ π.locSet h c v} (ℤ × ℤ) :=
  Rectangles.dyadicTree (fun q => (π.x q.1, π.y q.1)) (π.xy_inj.comp Subtype.val_injective)
    (π.σloc prev l h c v) (π.σloc_nonneg prev l h c v) (π.σloc_sum prev l h c v hg.1)
    (π.sc c) (π.rootX l h) (π.rootY l h c v) (rootW h) (π.rootH h c)
    (π.rootW_pos hg) (π.rootH_pos hg) (π.hroot l hg)

/-- Depth of the leaf (or heavy singleton) of `p`. -/
def lvl (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) : ℕ :=
  (π.tree prev l h c v p hg).leafLevel (π.scale l h) ⟨p, hg.1⟩

/-- `σ_e` of the leaf of `p`. -/
def lmass (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) : ℝ :=
  (π.tree prev l h c v p hg).mass (π.lvl prev l h c v p hg) ⟨p, hg.1⟩

/-- The leaf of `p` is regular: information `M ∈ [D, CD]`. -/
def Reg (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) : Prop :=
  π.lmass prev l h c v p hg ≤ 2 ^ (-π.scale l h) ∧
    2 ^ (-(π.Cc * π.scale l h)) ≤ π.lmass prev l h c v p hg

/-- The points of the depth-`k` cell `V`. -/
def Vset (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (k : ℕ) (V : ℤ × ℤ) :
    Finset (Fin N) :=
  univ.filter fun p => π.cellAt l h c v k p = V

/-- The horizontal interval (left end, width) of the depth-`k` cells with horizontal index `a`. -/
def newX (l : ℕ) (h : C × List (SegRec N)) (k : ℕ) (a : ℤ) : ℝ × ℝ :=
  (π.rootX l h + (a : ℝ) * (rootW h / 2 ^ k), rootW h / 2 ^ k)

/-- `P` is farther than `κ` times the sides from both midlines of its depth-`j` cell. -/
def farB (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (j : ℕ) (p : Fin N) : Bool :=
  decide (π.κ * (rootW h / 2 ^ j) <
      |π.x p - (π.rootX l h + (((π.cellAt l h c v j p).1 : ℝ) + 1 / 2) * (rootW h / 2 ^ j))| ∧
    π.κ * (π.rootH h c / 2 ^ j) <
      |π.sy c p - (π.rootY l h c v + (((π.cellAt l h c v j p).2 : ℝ) + 1 / 2) *
        (π.rootH h c / 2 ^ j))|)

/-- The centre selected by the parent of the leaf of `p` (`Rectangles.Tree.cen`). -/
def centre (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) : Fin N :=
  haveI : Nonempty {q // q ∈ π.locSet h c v} := ⟨⟨p, hg.1⟩⟩
  ((π.tree prev l h c v p hg).cen (π.scale l h) (π.lvl prev l h c v p hg - 1)
    ((π.tree prev l h c v p hg).cell (π.lvl prev l h c v p hg - 1) ⟨p, hg.1⟩)).1

/-- The record of a selected segment. -/
def selRec (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) : SegRec N :=
  if π.Reg prev l h c v p hg then
    { v := v, sel := true,
      lab := .leaf (π.lvl prev l h c v p hg)
        (π.cellAt l h c v (π.lvl prev l h c v p hg + π.b0) p),
      U := π.strip (hρ h) c v ∩ π.Vset l h c v (π.lvl prev l h c v p hg + π.b0)
        (π.cellAt l h c v (π.lvl prev l h c v p hg + π.b0) p),
      X := π.newX l h (π.lvl prev l h c v p hg + π.b0)
        (π.cellAt l h c v (π.lvl prev l h c v p hg + π.b0) p).1 }
  else
    { v := v, sel := true,
      lab := if π.lmass prev l h c v p hg ≤ 2 ^ (-π.scale l h) then
          .heavy (π.centre prev l h c v p hg) (π.farB l h c v (π.lvl prev l h c v p hg - 1) p)
        else .single,
      U := π.strip (hρ h) c v,
      X := hcell h.2 }

/-- **The record of segment `l+1`** from the history `h`, the point `p` and the new end cell `c`
(`RecRule.newRec`), with the records of the earlier segments given by `prev`. -/
def stepRec (l : ℕ) (prev : Fin N → C → List (SegRec N)) (h : C × List (SegRec N)) (p : Fin N)
    (c : C) : SegRec N :=
  if π.sel (l + 1) p c = true then
    if hg : π.Good h c (π.vIdx (hρ h) c p) p then π.selRec prev l h c (π.vIdx (hρ h) c p) p hg
    else { v := π.vIdx (hρ h) c p, sel := true, lab := .none,
           U := π.strip (hρ h) c (π.vIdx (hρ h) c p), X := hcell h.2 }
  else { v := π.vIdx (hρ h) c p, sel := false, lab := .none,
         U := π.strip (hρ h) c (π.vIdx (hρ h) c p), X := hcell h.2 }

/-- The records after `l` segments as a function of the point and the current end cell. -/
def RecF : ℕ → Fin N → C → List (SegRec N)
  | 0 => fun _ _ => []
  | l + 1 => fun p c => RecF l p (π.parent l c) ++
      [π.stepRec l (RecF l) (π.parent l c, RecF l p (π.parent l c)) p c]

theorem RecF_zero (p : Fin N) (c : C) : π.RecF 0 p c = [] := rfl

theorem RecF_succ (l : ℕ) (p : Fin N) (c : C) :
    π.RecF (l + 1) p c = π.RecF l p (π.parent l c) ++
      [π.stepRec l (π.RecF l) (π.parent l c, π.RecF l p (π.parent l c)) p c] := rfl

theorem length_RecF (l : ℕ) : ∀ (p : Fin N) (c : C), (π.RecF l p c).length = l := by
  induction l with
  | zero => intro p c; rfl
  | succ l ih => intro p c; rw [RecF_succ, List.length_append, ih]; rfl

/-! ### Properties of one step -/

theorem stepRec_v (l : ℕ) (prev : Fin N → C → List (SegRec N)) (h : C × List (SegRec N))
    (p : Fin N) (c : C) : (π.stepRec l prev h p c).v = π.vIdx (hρ h) c p := by
  unfold stepRec selRec
  split_ifs <;> rfl

theorem filter_univ_eq (s : Finset (Fin N)) (c : C) (X Y : Set ℝ) (hX : X = Set.univ)
    (hY : Y = Set.univ) :
    s = s.filter (fun p' => π.x p' ∈ X ∧ π.y p' - π.sc c * π.x p' ∈ Y) := by
  subst hX hY
  ext p'
  simp

theorem selRec_U (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) :
    ∃ X Y : Set ℝ, X.OrdConnected ∧ Y.OrdConnected ∧
      (π.selRec prev l h c v p hg).U = (π.strip (hρ h) c v).filter
        (fun p' => π.x p' ∈ X ∧ π.y p' - π.sc c * π.x p' ∈ Y) := by
  unfold selRec
  by_cases hr : π.Reg prev l h c v p hg
  · rw [if_pos hr]
    refine ⟨π.VX l h (π.lvl prev l h c v p hg + π.b0)
        (π.cellAt l h c v (π.lvl prev l h c v p hg + π.b0) p).1,
      π.VY l h c v (π.lvl prev l h c v p hg + π.b0)
        (π.cellAt l h c v (π.lvl prev l h c v p hg + π.b0) p).2,
      by unfold VX; exact Set.ordConnected_Ico, by unfold VY; exact Set.ordConnected_Ico, ?_⟩
    ext p'
    simp only [mem_inter, Vset, mem_filter, mem_univ, true_and]
    rw [π.cellAt_eq_iff (π.rootW_pos hg) (π.rootH_pos hg)]
  · rw [if_neg hr]
    exact ⟨Set.univ, Set.univ, Set.ordConnected_univ, Set.ordConnected_univ,
      π.filter_univ_eq (π.strip (hρ h) c v) c _ _ rfl rfl⟩

theorem stepRec_U (l : ℕ) (prev : Fin N → C → List (SegRec N)) (h : C × List (SegRec N))
    (p : Fin N) (c : C) :
    ∃ X Y : Set ℝ, X.OrdConnected ∧ Y.OrdConnected ∧
      (π.stepRec l prev h p c).U = (π.strip (hρ h) c (π.vIdx (hρ h) c p)).filter
        (fun p' => π.x p' ∈ X ∧ π.y p' - π.sc c * π.x p' ∈ Y) := by
  unfold stepRec
  by_cases hs : π.sel (l + 1) p c = true
  · rw [if_pos hs]
    by_cases hg : π.Good h c (π.vIdx (hρ h) c p) p
    · rw [dif_pos hg]; exact π.selRec_U prev l h c _ p hg
    · rw [dif_neg hg]
      exact ⟨Set.univ, Set.univ, Set.ordConnected_univ, Set.ordConnected_univ,
        π.filter_univ_eq (π.strip (hρ h) c (π.vIdx (hρ h) c p)) c _ _ rfl rfl⟩
  · rw [if_neg hs]
    exact ⟨Set.univ, Set.univ, Set.ordConnected_univ, Set.ordConnected_univ,
      π.filter_univ_eq (π.strip (hρ h) c (π.vIdx (hρ h) c p)) c _ _ rfl rfl⟩

theorem selRec_X (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p) :
    (π.selRec prev l h c v p hg).X = hcell h.2 ∨
      (0 < (π.selRec prev l h c v p hg).X.2 ∧ ∀ p' ∈ (π.selRec prev l h c v p hg).U,
        (π.selRec prev l h c v p hg).X.1 ≤ π.x p' ∧
          π.x p' < (π.selRec prev l h c v p hg).X.1 + (π.selRec prev l h c v p hg).X.2) := by
  unfold selRec
  by_cases hr : π.Reg prev l h c v p hg
  · rw [if_pos hr]
    right
    dsimp only
    refine ⟨div_pos (π.rootW_pos hg) (by positivity), fun p' hp' => ?_⟩
    rw [mem_inter] at hp'
    have h1 := hp'.2
    simp only [Vset, mem_filter, mem_univ, true_and] at h1
    have h2 := ((π.cellAt_eq_iff (π.rootW_pos hg) (π.rootH_pos hg) _ _ _).1 h1).1
    simp only [VX, Set.mem_Ico, add_one_mul] at h2
    simp only [newX]
    constructor <;> linarith [h2.1, h2.2]
  · rw [if_neg hr]; left; rfl

theorem stepRec_X (l : ℕ) (prev : Fin N → C → List (SegRec N)) (h : C × List (SegRec N))
    (p : Fin N) (c : C) :
    (π.stepRec l prev h p c).X = hcell h.2 ∨
      (0 < (π.stepRec l prev h p c).X.2 ∧ ∀ p' ∈ (π.stepRec l prev h p c).U,
        (π.stepRec l prev h p c).X.1 ≤ π.x p' ∧
          π.x p' < (π.stepRec l prev h p c).X.1 + (π.stepRec l prev h p c).X.2) := by
  unfold stepRec
  by_cases hs : π.sel (l + 1) p c = true
  · rw [if_pos hs]
    by_cases hg : π.Good h c (π.vIdx (hρ h) c p) p
    · rw [dif_pos hg]; exact π.selRec_X prev l h c _ p hg
    · rw [dif_neg hg]; left; rfl
  · rw [if_neg hs]; left; rfl

theorem stepRec_self (l : ℕ) (prev : Fin N → C → List (SegRec N)) (h : C × List (SegRec N))
    (p : Fin N) (c : C) (hsh : 0 < π.sh (hρ h) c) : p ∈ (π.stepRec l prev h p c).U := by
  have hs := π.mem_strip_self hsh p
  unfold stepRec
  by_cases h1 : π.sel (l + 1) p c = true
  · rw [if_pos h1]
    by_cases hg : π.Good h c (π.vIdx (hρ h) c p) p
    · rw [dif_pos hg]
      unfold selRec
      by_cases hr : π.Reg prev l h c (π.vIdx (hρ h) c p) p hg
      · rw [if_pos hr]
        exact mem_inter.2 ⟨hs, by simp [Vset]⟩
      · rw [if_neg hr]; exact hs
    · rw [dif_neg hg]; exact hs
  · rw [if_neg h1]; exact hs

/-! ### Hypotheses and invariants -/

/-- The hypotheses on the input. -/
structure Hyp : Prop where
  x_mem : ∀ p, 0 ≤ π.x p ∧ π.x p < 1
  A_ge : 1 ≤ π.A
  wc_pos : ∀ c, 0 < π.wc c
  mem_cell : ∀ l g, π.S g ∈ π.Icell (π.cell l (π.S g))
  cell_disj : ∀ l g g', π.cell l (π.S g) ≠ π.cell l (π.S g') →
    Disjoint (π.Icell (π.cell l (π.S g))) (π.Icell (π.cell l (π.S g')))
  cell_nest : ∀ l g, π.Icell (π.cell (l + 1) (π.S g)) ⊆ π.Icell (π.cell l (π.S g))

variable {π}

theorem sh_pos (hH : π.Hyp) {ρ : ℝ} (hρ0 : 0 < ρ) (c : C) : 0 < π.sh ρ c := by
  unfold sh
  exact mul_pos (mul_pos (by linarith [hH.A_ge]) (hH.wc_pos c)) hρ0

/-- **Invariants**: the horizontal cell has positive width, `p` lies in its spatial set, and the
spatial set lies in the horizontal cell. -/
theorem inv (hH : π.Hyp) (l : ℕ) : ∀ (p : Fin N) (c : C),
    0 < (hcell (π.RecF l p c)).2 ∧ p ∈ Usp (π.RecF l p c) ∧
      ∀ p' ∈ Usp (π.RecF l p c), (hcell (π.RecF l p c)).1 ≤ π.x p' ∧
        π.x p' < (hcell (π.RecF l p c)).1 + (hcell (π.RecF l p c)).2 := by
  induction l with
  | zero =>
    intro p c
    simp only [RecF_zero, hcell_nil, Usp_nil, mem_univ, zero_add, true_and]
    exact ⟨one_pos, fun p' _ => hH.x_mem p'⟩
  | succ l ih =>
    intro p c
    obtain ⟨h1, h2, h3⟩ := ih p (π.parent l c)
    rw [RecF_succ, hcell_concat, Usp_concat]
    have hsh : 0 < π.sh (hρ (π.parent l c, π.RecF l p (π.parent l c))) c := sh_pos hH h1 c
    refine ⟨?_, mem_inter.2 ⟨h2, π.stepRec_self l _ _ p c hsh⟩, ?_⟩
    · rcases π.stepRec_X l (π.RecF l) (π.parent l c, π.RecF l p (π.parent l c)) p c with
        hX | ⟨hX, -⟩
      · rw [hX]; exact h1
      · exact hX
    · intro p' hp'
      rw [mem_inter] at hp'
      rcases π.stepRec_X l (π.RecF l) (π.parent l c, π.RecF l p (π.parent l c)) p c with
        hX | ⟨-, hX⟩
      · rw [hX]; exact h3 p' hp'.1
      · exact hX p' hp'.2

variable (π)

/-! ### Histories of flags -/

/-- The history after `l` segments: end cell and records. -/
def hist (l : ℕ) (g : Φ) : C × List (SegRec N) := π.histW (π.RecF l) l g

/-- The end cell of segment `l+1`. -/
def cOf (l : ℕ) (g : Φ) : C := π.cell (l + 1) (π.S g)

/-- The strip of segment `l+1`. -/
def vOf (l : ℕ) (g : Φ) : ℤ := π.vIdx (hρ (π.hist l g)) (π.cOf l g) (π.P g)

/-- The record of segment `l+1`. -/
def recOf (l : ℕ) (g : Φ) : SegRec N := π.stepRec l (π.RecF l) (π.hist l g) (π.P g) (π.cOf l g)

/-- The strip of segment `l+1` as a point set. -/
def stripOf (l : ℕ) (g : Φ) : Finset (Fin N) :=
  π.strip (hρ (π.hist l g)) (π.cOf l g) (π.vOf l g)

theorem hist_fst (l : ℕ) (g : Φ) : (π.hist l g).1 = π.cell l (π.S g) := rfl

theorem hist_snd (l : ℕ) (g : Φ) : (π.hist l g).2 = π.RecF l (π.P g) (π.cell l (π.S g)) := rfl

theorem hist_succ (l : ℕ) (g : Φ) :
    π.hist (l + 1) g = (π.cOf l g, (π.hist l g).2 ++ [π.recOf l g]) := by
  unfold hist histW recOf cOf
  rw [RecF_succ, ← π.cell_parent]
  rfl

theorem vOf_eq_rec (l : ℕ) (g : Φ) : π.vOf l g = (π.recOf l g).v :=
  (π.stepRec_v l (π.RecF l) (π.hist l g) (π.P g) (π.cOf l g)).symm

theorem hist_succ_inj {l : ℕ} {g g' : Φ} (h : π.hist (l + 1) g = π.hist (l + 1) g') :
    π.hist l g = π.hist l g' ∧ π.cOf l g = π.cOf l g' ∧ π.recOf l g = π.recOf l g' := by
  rw [π.hist_succ, π.hist_succ] at h
  obtain ⟨hc, hr⟩ := Prod.mk.inj h
  have hlen : (π.hist l g).2.length = (π.hist l g').2.length := by
    rw [hist_snd, hist_snd, length_RecF, length_RecF]
  obtain ⟨h1, h2⟩ := List.append_inj hr hlen
  have h3 : π.recOf l g = π.recOf l g' := List.singleton_inj.1 h2
  refine ⟨Prod.ext ?_ h1, hc, h3⟩
  rw [hist_fst, hist_fst, π.cell_parent l (π.S g), π.cell_parent l (π.S g')]
  exact congrArg (π.parent l) hc

variable {π}

theorem hist_props (hH : π.Hyp) (l : ℕ) (g : Φ) :
    0 < hρ (π.hist l g) ∧ π.P g ∈ Usp (π.hist l g).2 ∧
      ∀ p' ∈ Usp (π.hist l g).2, hx0 (π.hist l g) ≤ π.x p' ∧
        π.x p' < hx0 (π.hist l g) + hρ (π.hist l g) :=
  inv hH l (π.P g) (π.cell l (π.S g))

theorem P_mem_strip (hH : π.Hyp) (l : ℕ) (g : Φ) : π.P g ∈ π.stripOf l g :=
  π.mem_strip_self (sh_pos hH (hist_props hH l g).1 _) (π.P g)

/-- `P` of a flag is an admissible root point of its segment. -/
theorem good_of_flag (hH : π.Hyp) (l : ℕ) (g : Φ) :
    π.Good (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) := by
  obtain ⟨h1, h2, h3⟩ := hist_props hH l g
  have hsh : 0 < π.sh (hρ (π.hist l g)) (π.cOf l g) := sh_pos hH h1 _
  exact ⟨π.mem_locSet.2 ⟨h2, π.mem_strip_self hsh _, h3 _ h2⟩, h1, hsh⟩

variable (π)

/-! ## The filtration (`Rectangles.SegModel`) -/

/-- Observation type: history, then the new end cell, then the strip. -/
abbrev Obs (N : ℕ) (C : Type) := C × List (SegRec N) × Option (C × Option ℤ)

/-- `obs (3l)` = history after `l` segments, `obs (3l+1)` adds the end cell of segment `l+1`,
`obs (3l+2)` adds its strip. -/
def obs (k : ℕ) (g : Φ) : Obs N C :=
  if k % 3 = 0 then ((π.hist (k / 3) g).1, (π.hist (k / 3) g).2, none)
  else if k % 3 = 1 then
    ((π.hist (k / 3) g).1, (π.hist (k / 3) g).2, some (π.cOf (k / 3) g, none))
  else ((π.hist (k / 3) g).1, (π.hist (k / 3) g).2,
    some (π.cOf (k / 3) g, some (π.vOf (k / 3) g)))

theorem obs_three (l : ℕ) (g : Φ) :
    π.obs (3 * l) g = ((π.hist l g).1, (π.hist l g).2, none) := by
  rw [obs, if_pos (show 3 * l % 3 = 0 by omega), show 3 * l / 3 = l by omega]

theorem obs_three1 (l : ℕ) (g : Φ) :
    π.obs (3 * l + 1) g = ((π.hist l g).1, (π.hist l g).2, some (π.cOf l g, none)) := by
  rw [obs, if_neg (show ¬ (3 * l + 1) % 3 = 0 by omega),
    if_pos (show (3 * l + 1) % 3 = 1 by omega), show (3 * l + 1) / 3 = l by omega]

theorem obs_three2 (l : ℕ) (g : Φ) :
    π.obs (3 * l + 2) g =
      ((π.hist l g).1, (π.hist l g).2, some (π.cOf l g, some (π.vOf l g))) := by
  rw [obs, if_neg (show ¬ (3 * l + 2) % 3 = 0 by omega),
    if_neg (show ¬ (3 * l + 2) % 3 = 1 by omega), show (3 * l + 2) / 3 = l by omega]

theorem obs3_eq (l : ℕ) (g g' : Φ) :
    π.obs (3 * l) g = π.obs (3 * l) g' ↔ π.hist l g = π.hist l g' := by
  rw [obs_three, obs_three]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (Prod.mk.inj h2).1
  · intro h; rw [h]

theorem obs31_eq (l : ℕ) (g g' : Φ) :
    π.obs (3 * l + 1) g = π.obs (3 * l + 1) g' ↔
      π.hist l g = π.hist l g' ∧ π.cOf l g = π.cOf l g' := by
  rw [obs_three1, obs_three1]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact ⟨Prod.ext h1 h3, (Prod.mk.inj (Option.some.inj h4)).1⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

theorem obs32_eq (l : ℕ) (g g' : Φ) :
    π.obs (3 * l + 2) g = π.obs (3 * l + 2) g' ↔
      π.hist l g = π.hist l g' ∧ π.cOf l g = π.cOf l g' ∧ π.vOf l g = π.vOf l g' := by
  rw [obs_three2, obs_three2]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    obtain ⟨h5, h6⟩ := Prod.mk.inj (Option.some.inj h4)
    exact ⟨Prod.ext h1 h3, h5, Option.some.inj h6⟩
  · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3]

theorem obs_succ' (k : ℕ) (g g' : Φ) (h : π.obs (k + 1) g = π.obs (k + 1) g') :
    π.obs k g = π.obs k g' := by
  obtain ⟨l, rfl | rfl | rfl⟩ : ∃ l, k = 3 * l ∨ k = 3 * l + 1 ∨ k = 3 * l + 2 :=
    ⟨k / 3, by omega⟩
  · exact (π.obs3_eq l g g').2 ((π.obs31_eq l g g').1 h).1
  · obtain ⟨h1, h2, -⟩ := (π.obs32_eq l g g').1 h
    exact (π.obs31_eq l g g').2 ⟨h1, h2⟩
  · rw [show 3 * l + 2 + 1 = 3 * (l + 1) by ring] at h
    obtain ⟨h1, h2, h3⟩ := π.hist_succ_inj ((π.obs3_eq (l + 1) g g').1 h)
    refine (π.obs32_eq l g g').2 ⟨h1, h2, ?_⟩
    rw [vOf_eq_rec, vOf_eq_rec, h3]

/-- **The segment model** (`Rectangles.SegModel`): flags with their probability, the observations
`obs`, and the end angle cells. -/
def model : Rectangles.SegModel Φ (Obs N C) C where
  μ := π.μ
  nonneg g := (π.μ_pos g).le
  total := π.μ_sum
  obs := π.obs
  obs_zero g g' := by
    have h0 := π.obs_three 0 g
    have h1 := π.obs_three 0 g'
    simp only [mul_zero] at h0 h1
    rw [h0, h1, hist_fst, hist_fst, hist_snd, hist_snd, π.cell_zero (π.S g) (π.S g')]
    rfl
  obs_succ := π.obs_succ'
  ang l g := π.cell l (π.S g)
  ang_zero g g' := π.cell_zero _ _
  ang_succ l g g' h := by
    show π.cell l (π.S g) = π.cell l (π.S g')
    rw [π.cell_parent l (π.S g), π.cell_parent l (π.S g')]
    exact congrArg (π.parent l) h
  hist_ang l g g' h := congrArg Prod.fst ((π.obs3_eq l g g').1 h)
  step_ang l g g' h := ((π.obs31_eq l g g').1 h).2
  ang_step l g g' h1 h2 := (π.obs31_eq l g g').2 ⟨(π.obs3_eq l g g').1 h1, h2⟩

theorem model_obs : π.model.obs = π.obs := rfl

theorem model_μ : π.model.μ = π.μ := rfl

theorem model_ang (l : ℕ) (g : Φ) : π.model.ang l g = π.cell l (π.S g) := rfl

/-! ## The local masses (`Rectangles.SegModel.RData`) -/

/-- `rr (3l) = r(I_l, U_l)`, `rr (3l+1) = r(I_{l+1}, U_l)`, `rr (3l+2) = r(I_{l+1}, U_l ∩ strip)`,
with `U_l = Usp` the spatial set. -/
def rr (k : ℕ) (g : Φ) : ℝ :=
  if k % 3 = 0 then π.r (π.Icell (π.hist (k / 3) g).1) (Usp (π.hist (k / 3) g).2)
  else if k % 3 = 1 then π.r (π.Icell (π.cOf (k / 3) g)) (Usp (π.hist (k / 3) g).2)
  else π.r (π.Icell (π.cOf (k / 3) g)) (Usp (π.hist (k / 3) g).2 ∩ π.stripOf (k / 3) g)

theorem rr_three (l : ℕ) (g : Φ) :
    π.rr (3 * l) g = π.r (π.Icell (π.hist l g).1) (Usp (π.hist l g).2) := by
  rw [rr, if_pos (show 3 * l % 3 = 0 by omega), show 3 * l / 3 = l by omega]

theorem rr_three1 (l : ℕ) (g : Φ) :
    π.rr (3 * l + 1) g = π.r (π.Icell (π.cOf l g)) (Usp (π.hist l g).2) := by
  rw [rr, if_neg (show ¬ (3 * l + 1) % 3 = 0 by omega),
    if_pos (show (3 * l + 1) % 3 = 1 by omega), show (3 * l + 1) / 3 = l by omega]

theorem rr_three2 (l : ℕ) (g : Φ) :
    π.rr (3 * l + 2) g = π.r (π.Icell (π.cOf l g)) (Usp (π.hist l g).2 ∩ π.stripOf l g) := by
  rw [rr, if_neg (show ¬ (3 * l + 2) % 3 = 0 by omega),
    if_neg (show ¬ (3 * l + 2) % 3 = 1 by omega), show (3 * l + 2) / 3 = l by omega]

/-- The local mass of §5 is positive at a flag (`P ∈ A_I ∩ U`). -/
def Rpos : Prop := ∀ g (I : Set ℝ) (U : Finset (Fin N)), π.S g ∈ I → π.P g ∈ U → 0 < π.r I U

/-- §5: `r ≤ 1` for the initial cell and all points. -/
def Rinit : Prop := ∀ s, π.r (π.Icell (π.cell 0 s)) univ ≤ 1

theorem rr_meas (k : ℕ) (g g' : Φ) (h : π.model.obs k g = π.model.obs k g') :
    π.rr k g = π.rr k g' := by
  rw [model_obs] at h
  obtain ⟨l, rfl | rfl | rfl⟩ : ∃ l, k = 3 * l ∨ k = 3 * l + 1 ∨ k = 3 * l + 2 :=
    ⟨k / 3, by omega⟩
  · rw [rr_three, rr_three, (π.obs3_eq l g g').1 h]
  · obtain ⟨h1, h2⟩ := (π.obs31_eq l g g').1 h
    rw [rr_three1, rr_three1, h1, h2]
  · obtain ⟨h1, h2, h3⟩ := (π.obs32_eq l g g').1 h
    rw [rr_three2, rr_three2, stripOf, stripOf, h1, h2, h3]

variable {π}

theorem rr_pos (hH : π.Hyp) (hpos : π.Rpos) (k : ℕ) (g : Φ) : 0 < π.rr k g := by
  obtain ⟨l, rfl | rfl | rfl⟩ : ∃ l, k = 3 * l ∨ k = 3 * l + 1 ∨ k = 3 * l + 2 :=
    ⟨k / 3, by omega⟩
  · rw [rr_three]; exact hpos g _ _ (hH.mem_cell l g) (hist_props hH l g).2.1
  · rw [rr_three1]; exact hpos g _ _ (hH.mem_cell (l + 1) g) (hist_props hH l g).2.1
  · rw [rr_three2]
    exact hpos g _ _ (hH.mem_cell (l + 1) g)
      (mem_inter.2 ⟨(hist_props hH l g).2.1, P_mem_strip hH l g⟩)

theorem rr_init (hinit : π.Rinit) (g : Φ) : π.rr 0 g ≤ 1 := by
  have := π.rr_three 0 g
  simp only [mul_zero] at this
  rw [this, hist_snd, RecF_zero, Usp_nil]
  exact hinit (π.S g)

theorem rr_ang_eq5_1 (hH : π.Hyp) {q Cq : ℝ} (h10 : R_eq5_1 π.r q Cq) (l : ℕ) (g : Φ) (R : Finset Φ)
    (hR : ∀ g' ∈ R, π.model.obs (3 * l) g' = π.model.obs (3 * l) g)
    (hinj : Set.InjOn (π.model.obs (3 * l + 1)) R) :
    ∑ g' ∈ R, π.rr (3 * l + 1) g' ^ q ≤ Cq * π.rr (3 * l) g ^ q := by
  have hh : ∀ g' ∈ R, π.hist l g' = π.hist l g := fun g' hg' => (π.obs3_eq l g' g).1 (hR g' hg')
  have key : ∑ i : {x // x ∈ R}, π.r (π.Icell (π.cOf l i.1)) (Usp (π.hist l g).2) ^ q ≤
      Cq * π.r (π.Icell (π.hist l g).1) (Usp (π.hist l g).2) ^ q := by
    refine h10 _ _ (by unfold Icell; exact Set.ordConnected_Ico) {x // x ∈ R}
      (fun i => π.Icell (π.cOf l i.1)) (fun i => by unfold Icell; exact Set.ordConnected_Ico)
      (fun i => ?_) ?_
    · have := hH.cell_nest l i.1
      rw [← hh i.1 i.2]
      exact this
    · intro i i' hii'
      have hne : i.1 ≠ i'.1 := fun e => hii' (Subtype.ext e)
      have hobs : π.obs (3 * l + 1) i.1 ≠ π.obs (3 * l + 1) i'.1 :=
        fun e => hne (hinj i.2 i'.2 e)
      have hc : π.cOf l i.1 ≠ π.cOf l i'.1 := by
        intro e; apply hobs
        exact (π.obs31_eq l i.1 i'.1).2 ⟨(hh i.1 i.2).trans (hh i'.1 i'.2).symm, e⟩
      exact hH.cell_disj (l + 1) i.1 i'.1 hc
  rw [← Finset.sum_coe_sort R, rr_three]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) key
  rw [rr_three1, hh i.1 i.2]

variable (π) in
/-- The summand of (5.4) for strip `k`. -/
def stripMass (c : C) (U : Finset (Fin N)) (ρ : ℝ) (k : ℤ) : ℝ :=
  π.r (π.Icell c) (U.filter fun P => π.y P - π.sc c * π.x P ∈
    Set.Ico (0 + (k : ℝ) * (π.A * π.wc c * ρ)) (0 + ((k : ℝ) + 1) * (π.A * π.wc c * ρ)))

theorem rr_vert_eq5_4 (hH : π.Hyp) {Cv : ℝ} (h13 : R_eq5_4 π.x π.y π.r Cv) (l : ℕ) (g : Φ)
    (R : Finset Φ) (hR : ∀ g' ∈ R, π.model.obs (3 * l + 1) g' = π.model.obs (3 * l + 1) g)
    (hinj : Set.InjOn (π.model.obs (3 * l + 1 + 1)) R) :
    ∑ g' ∈ R, π.rr (3 * l + 1 + 1) g' ≤ Cv * π.rr (3 * l + 1) g := by
  have hh : ∀ g' ∈ R, π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g :=
    fun g' hg' => (π.obs31_eq l g' g).1 (hR g' hg')
  have hv : Set.InjOn (π.vOf l) R := by
    intro a ha b hb hab
    apply hinj ha hb
    show π.obs (3 * l + 2) a = π.obs (3 * l + 2) b
    exact (π.obs32_eq l a b).2 ⟨(hh a ha).1.trans (hh b hb).1.symm,
      (hh a ha).2.trans (hh b hb).2.symm, hab⟩
  obtain ⟨hρ0, -, hU⟩ := hist_props hH l g
  have e1 : ∀ g' ∈ R, π.rr (3 * l + 1 + 1) g' =
      π.stripMass (π.cOf l g) (Usp (π.hist l g).2) (hρ (π.hist l g)) (π.vOf l g') := by
    intro g' hg'
    obtain ⟨h1, h2⟩ := hh g' hg'
    rw [show 3 * l + 1 + 1 = 3 * l + 2 from rfl, rr_three2, stripOf, h1, h2, stripMass,
      inter_strip_eq]
  calc ∑ g' ∈ R, π.rr (3 * l + 1 + 1) g'
      = ∑ g' ∈ R, π.stripMass (π.cOf l g) (Usp (π.hist l g).2) (hρ (π.hist l g)) (π.vOf l g') :=
        sum_congr rfl e1
    _ = ∑ k ∈ R.image (π.vOf l),
          π.stripMass (π.cOf l g) (Usp (π.hist l g).2) (hρ (π.hist l g)) k :=
        (Finset.sum_image hv).symm
    _ ≤ Cv * π.r (π.Icell (π.cOf l g)) (Usp (π.hist l g).2) :=
        h13 (π.Icell (π.cOf l g)) (by unfold Icell; exact Set.ordConnected_Ico)
          (π.sc (π.cOf l g)) (π.wc (π.cOf l g))
          (fun s hs => by unfold Icell at hs; exact ⟨hs.1, hs.2.le⟩)
          (Usp (π.hist l g).2) (hx0 (π.hist l g)) (hρ (π.hist l g))
          (fun P hP => ⟨(hU P hP).1, (hU P hP).2.le⟩) π.A hH.A_ge
          (mul_pos (hH.wc_pos _) hρ0) 0 (R.image (π.vOf l))
    _ = Cv * π.rr (3 * l + 1) g := by rw [rr_three1]

theorem rr_space_eq5_3 {C8 : ℝ} (h12 : R_eq5_3 π.x π.y π.r C8) (l : ℕ) (g : Φ) :
    π.rr (3 * l + 2 + 1) g ≤ C8 * π.rr (3 * l + 2) g := by
  rw [show 3 * l + 2 + 1 = 3 * (l + 1) by ring, rr_three, rr_three2, π.hist_succ]
  dsimp only
  rw [Usp_concat]
  obtain ⟨X, Y, hX, hY, hU⟩ := π.stepRec_U l (π.RecF l) (π.hist l g) (π.P g) (π.cOf l g)
  rw [show π.recOf l g = π.stepRec l (π.RecF l) (π.hist l g) (π.P g) (π.cOf l g) from rfl, hU,
    Finset.inter_filter]
  exact h12 (π.Icell (π.cOf l g)) (by unfold Icell; exact Set.ordConnected_Ico)
    (π.sc (π.cOf l g)) (π.wc (π.cOf l g))
    (fun s hs => by unfold Icell at hs; exact ⟨hs.1, hs.2.le⟩) _ X Y hX hY

variable (π)

/-- **The local masses** (`Rectangles.SegModel.RData`) of the segment model, from (5.1), (5.4), (5.3),
the positivity and the initial bound of §5. -/
def rdata (hH : π.Hyp) {q Cq Cv C8 : ℝ} (h10 : R_eq5_1 π.r q Cq) (h13 : R_eq5_4 π.x π.y π.r Cv)
    (h12 : R_eq5_3 π.x π.y π.r C8) (hpos : π.Rpos) (hinit : π.Rinit) :
    π.model.RData q Cq Cv C8 where
  rr := π.rr
  meas := π.rr_meas
  pos := rr_pos hH hpos
  init := rr_init hinit
  ang_eq5_1 := rr_ang_eq5_1 hH h10
  vert_eq5_4 := rr_vert_eq5_4 hH h13
  space_eq5_3 := rr_space_eq5_3 h12

theorem rdata_rr (hH : π.Hyp) {q Cq Cv C8 : ℝ} (h10 : R_eq5_1 π.r q Cq) (h13 : R_eq5_4 π.x π.y π.r Cv)
    (h12 : R_eq5_3 π.x π.y π.r C8) (hpos : π.Rpos) (hinit : π.Rinit) :
    (π.rdata hH h10 h13 h12 hpos hinit).rr = π.rr := rfl

/-! ## The rule (`Rectangles.RecRule`) and the final atom -/

/-- **The rule of §6.1** (`Rectangles.RecRule`): end cells, parents, and the record of each segment. -/
def rule : Rectangles.RecRule (Fin N) ℝ C (SegRec N) where
  cell := π.cell
  parent := π.parent
  cell_parent := π.cell_parent
  newRec l h p c := π.stepRec l (π.RecF l) h p c

theorem rule_Rec (l : ℕ) : π.rule.Rec l = π.RecF l := by
  induction l with
  | zero => funext p c; rfl
  | succ l ih =>
    funext p c
    show π.rule.Rec l p (π.parent l c) ++
      [π.stepRec l (π.RecF l) (π.parent l c, π.rule.Rec l p (π.parent l c)) p c] = _
    rw [ih]; rfl

theorem rule_hist (l : ℕ) (g : Φ) : π.rule.hist l (π.P g) (π.S g) = π.hist l g := by
  unfold Rectangles.RecRule.hist
  rw [π.rule.recs_eq, rule_Rec]
  rfl

/-- The slope interval of the end cell after `n` segments. -/
def cellF (n : ℕ) (g : Φ) : Set ℝ := π.Icell (π.cell n (π.S g))

/-- The label set of the path atom after `n` segments (`Rectangles.RecRule.labelSet`). -/
def labF (n : ℕ) (g : Φ) : Set (Fin N) := π.rule.labelSet n (π.P g) (π.cell n (π.S g))

variable {π}

theorem cell_eq_iff_mem (hH : π.Hyp) (n : ℕ) (g g' : Φ) :
    π.cell n (π.S g') = π.cell n (π.S g) ↔ π.S g' ∈ π.Icell (π.cell n (π.S g)) := by
  constructor
  · intro h; rw [← h]; exact hH.mem_cell n g'
  · intro h
    by_contra hne
    exact Set.disjoint_left.1 (hH.cell_disj n g' g hne) (hH.mem_cell n g') h

/-- **The path atom** (`hatom` of `Rectangles.SegModel.path_end`): the atom of the history after `n`
segments is `{S ∈ I_f} ∩ {P ∈ U_f}` with `I_f` the end cell and `U_f` the label set. -/
theorem obs_final (hH : π.Hyp) (n : ℕ) (g g' : Φ) :
    π.model.obs (3 * n) g' = π.model.obs (3 * n) g ↔ (π.S g' ∈ π.cellF n g ∧ π.P g' ∈ π.labF n g) := by
  have e : π.model.obs (3 * n) g' = π.model.obs (3 * n) g ↔ π.hist n g' = π.hist n g :=
    π.obs3_eq n g' g
  rw [e, ← π.rule_hist n g', ← π.rule_hist n g, π.rule.hist_eq_iff]
  show (π.cell n (π.S g') = π.cell n (π.S g) ∧ π.P g' ∈ π.labF n g) ↔ _
  rw [cell_eq_iff_mem hH]
  rfl

theorem hist_eq_of_atom (hH : π.Hyp) {n : ℕ} {g g' : Φ} (hS : π.S g' ∈ π.cellF n g)
    (hP : π.P g' ∈ π.labF n g) : π.hist n g' = π.hist n g :=
  (π.obs3_eq n g' g).1 ((obs_final hH n g g').2 ⟨hS, hP⟩)

theorem self_mem_labF (n : ℕ) (g : Φ) : π.P g ∈ π.labF n g := by
  show π.rule.Rec n (π.P g) (π.cell n (π.S g)) = π.rule.Rec n (π.P g) (π.cell n (π.S g))
  rfl

theorem labF_sub_Usp (hH : π.Hyp) (n : ℕ) (g : Φ) {p : Fin N} (hp : p ∈ π.labF n g) :
    p ∈ Usp (π.hist n g).2 := by
  have e : π.RecF n p (π.cell n (π.S g)) = π.RecF n (π.P g) (π.cell n (π.S g)) := by
    have := hp
    unfold labF Rectangles.RecRule.labelSet at this
    rw [Set.mem_ofPred_eq, rule_Rec] at this
    exact this
  rw [hist_snd, ← e]
  exact (inv hH n p (π.cell n (π.S g))).2.1

variable (π)

/-- The `r` to be used in `Rectangles.SegModel.path_end`: on the final atoms it is the local mass of
the end cell and the spatial set `Usp` of the path (which contains the label set), elsewhere it
is `π.r`. -/
def rEnd (n : ℕ) (I : Set ℝ) (U : Set (Fin N)) : ℝ :=
  if h : ∃ g, π.cellF n g = I ∧ π.labF n g = U then π.rr (3 * n) h.choose
  else π.r I (univ.filter fun p => p ∈ U)

variable {π}

/-- `hrf` of `Rectangles.SegModel.path_end`. -/
theorem rEnd_rf (hH : π.Hyp) (n : ℕ) (g : Φ) :
    π.rr (3 * n) g = π.rEnd n (π.cellF n g) (π.labF n g) := by
  have hex : ∃ g0, π.cellF n g0 = π.cellF n g ∧ π.labF n g0 = π.labF n g := ⟨g, rfl, rfl⟩
  rw [rEnd, dif_pos hex]
  have hspec := hex.choose_spec
  generalize hex.choose = g0 at hspec ⊢
  obtain ⟨h1, h2⟩ := hspec
  have hS : π.S g0 ∈ π.cellF n g := by rw [← h1]; exact hH.mem_cell n _
  have hP : π.P g0 ∈ π.labF n g := by rw [← h2]; exact self_mem_labF n _
  rw [rr_three, rr_three, hist_eq_of_atom hH hS hP]

/-- (5.2) for every event contained in `{S ∈ I, P ∈ U}` (`Flags.lemma5_1_eq5_2` in this form). -/
def R_eq5_2 (π : Proc N Φ C) (d L E11 : ℝ) : Prop :=
  ∀ (I : Set ℝ) (U : Finset (Fin N)) (E : Finset Φ), (∀ g ∈ E, π.S g ∈ I ∧ π.P g ∈ U) →
    0 < ∑ g ∈ E, π.μ g →
    -Real.logb 2 (π.r I U) ≤ d * (-Real.logb 2 (∑ g ∈ E, π.μ g)) +
      (1 - d) * max (-Real.logb 2 (∑ g ∈ E, π.μ g) - L) 0 + E11

/-- `h11` of `Rectangles.SegModel.path_end` for `rEnd`. -/
theorem rEnd_eq5_2 (hH : π.Hyp) {d L E11 : ℝ} (h11 : π.R_eq5_2 d L E11) (n : ℕ) (I : Set ℝ)
    (U : Set (Fin N)) (hpos : 0 < Rectangles.SegModel.probSU π.model.μ π.P π.S I U) :
    -Real.logb 2 (π.rEnd n I U) ≤
      d * (-Real.logb 2 (Rectangles.SegModel.probSU π.model.μ π.P π.S I U)) +
        (1 - d) * max (-Real.logb 2 (Rectangles.SegModel.probSU π.model.μ π.P π.S I U) - L) 0 + E11 := by
  unfold Rectangles.SegModel.probSU at hpos ⊢
  unfold rEnd
  split_ifs with hex
  · have hspec := hex.choose_spec
    generalize hex.choose = g0 at hspec ⊢
    obtain ⟨h1, h2⟩ := hspec
    rw [rr_three]
    refine h11 _ _ _ (fun g' hg' => ?_) hpos
    rw [mem_filter] at hg'
    obtain ⟨-, hS, hP⟩ := hg'
    rw [← h1] at hS
    rw [← h2] at hP
    have := hist_eq_of_atom hH hS hP
    refine ⟨hS, ?_⟩
    rw [← this]
    exact (hist_props hH n g').2.1
  · refine h11 _ _ _ (fun g' hg' => ?_) hpos
    rw [mem_filter] at hg'
    exact ⟨hg'.2.1, mem_filter.2 ⟨mem_univ _, hg'.2.2⟩⟩

variable (π)

/-! ## Objects of a selected segment (for Lemma 5.3, §6.4, §3.2, §6.3) -/

/-- Segment `l+1` of the flag is selected. -/
def selected (l : ℕ) (g : Φ) : Prop := π.sel (l + 1) (π.P g) (π.cOf l g) = true

/-- The atom given which `σ_e` of segment `l+1` is taken: same history, end cell and strip as
`g`, selected. -/
def atom (l : ℕ) (g : Φ) : Finset Φ := π.atomW (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g)

/-- The root point set of segment `l+1`. -/
def locOf (l : ℕ) (g : Φ) : Finset (Fin N) := π.locSet (π.hist l g) (π.cOf l g) (π.vOf l g)

theorem mem_atom (l : ℕ) (g g' : Φ) :
    g' ∈ π.atom l g ↔ π.model.obs (3 * l + 2) g' = π.model.obs (3 * l + 2) g ∧ π.selected l g' := by
  rw [model_obs, obs32_eq]
  unfold atom atomW selected
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h1' : π.hist l g' = π.hist l g := h1
    have h2' : π.cOf l g' = π.cOf l g := h2
    refine ⟨⟨h1', h2', ?_⟩, ?_⟩
    · show π.vIdx (hρ (π.hist l g')) (π.cOf l g') (π.P g') = _
      rw [h1', h2']; exact h3
    · rw [h2']; exact h4
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · have : π.vIdx (hρ (π.hist l g')) (π.cOf l g') (π.P g') = π.vOf l g := h3
      rw [h1, h2] at this; exact this
    · have : π.sel (l + 1) (π.P g') (π.cOf l g') = true := h4
      rw [h2] at this; exact this

variable {π}

theorem atom_sub_loc (hH : π.Hyp) (l : ℕ) (g g' : Φ) (hg' : g' ∈ π.atom l g) :
    π.P g' ∈ π.locOf l g := by
  obtain ⟨h1, -⟩ := (π.mem_atom l g g').1 hg'
  obtain ⟨hh, hc, hv⟩ := (π.obs32_eq l g' g).1 h1
  have := (good_of_flag hH l g').1
  rw [hh, hc, hv] at this
  exact this

theorem self_mem_atom (l : ℕ) (g : Φ) (hs : π.selected l g) : g ∈ π.atom l g :=
  (π.mem_atom l g g).2 ⟨rfl, hs⟩

/-- The spatial tree of segment `l+1` (`Rectangles.Tree` on the root points, with `σ_e`). -/
def treeOf (hH : π.Hyp) (l : ℕ) (g : Φ) : Rectangles.Tree {q // q ∈ π.locOf l g} (ℤ × ℤ) :=
  π.tree (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) (good_of_flag hH l g)

/-- The point `P` of the flag as a root point. -/
def ptOf (hH : π.Hyp) (l : ℕ) (g : Φ) : {q // q ∈ π.locOf l g} :=
  ⟨π.P g, (good_of_flag hH l g).1⟩

/-- **`σ_e` is the conditional law of `P` given the atom** (history, end cell, strip, selection). -/
theorem sigmaE_eq (hH : π.Hyp) (l : ℕ) (g : Φ) (hs : π.selected l g) (q : {q // q ∈ π.locOf l g}) :
    (treeOf hH l g).σ q =
      (∑ g' ∈ (π.atom l g).filter (fun g' => π.P g' = q.1), π.μ g') / ∑ g' ∈ π.atom l g, π.μ g' := by
  have hZ : π.σZ (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) = ∑ g' ∈ π.atom l g, π.μ g' :=
    Finset.sum_fiberwise_of_maps_to (fun g' hg' => atom_sub_loc hH l g g' hg') _
  have hpos : 0 < ∑ g' ∈ π.atom l g, π.μ g' :=
    lt_of_lt_of_le (π.μ_pos g)
      (single_le_sum (fun g' _ => (π.μ_pos g').le) (self_mem_atom l g hs))
  show π.σloc (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) q = _
  unfold σloc
  rw [hZ, if_pos hpos]
  rfl

variable (π)

/-- The scale `D` of segment `l+1`. -/
def Dsc (l : ℕ) (g : Φ) : ℝ := π.scale l (π.hist l g)

variable {π}

/-- Depth of the leaf (or heavy singleton) of `P`. -/
def leafDepth (hH : π.Hyp) (l : ℕ) (g : Φ) : ℕ :=
  (treeOf hH l g).leafLevel (π.Dsc l g) (ptOf hH l g)

/-- `σ_e` of the leaf of `P`; `M = -log₂ leafMass`. -/
def leafMass (hH : π.Hyp) (l : ℕ) (g : Φ) : ℝ :=
  (treeOf hH l g).mass (leafDepth hH l g) (ptOf hH l g)

/-- Regular leaf (`M ∈ [D, CD]`). -/
def Regular (hH : π.Hyp) (l : ℕ) (g : Φ) : Prop :=
  π.selected l g ∧ leafMass hH l g ≤ 2 ^ (-π.Dsc l g) ∧
    2 ^ (-(π.Cc * π.Dsc l g)) ≤ leafMass hH l g

/-- The event `𝒪`: a leaf of information `M > CD`. -/
def Over (hH : π.Hyp) (l : ℕ) (g : Φ) : Prop :=
  π.selected l g ∧ leafMass hH l g ≤ 2 ^ (-π.Dsc l g) ∧
    leafMass hH l g < 2 ^ (-(π.Cc * π.Dsc l g))

/-- A heavy singleton. -/
def HeavySingle (hH : π.Hyp) (l : ℕ) (g : Φ) : Prop :=
  π.selected l g ∧ 2 ^ (-π.Dsc l g) < leafMass hH l g

/-- The horizontal index of the depth-`j` cell `Q_j(P)`. -/
def Xidx (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : ℤ := ((treeOf hH l g).cell j (ptOf hH l g)).1

/-- The horizontal cell `X_j` of `Q_j(P)`. -/
def Xcell (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : Set ℝ := π.VX l (π.hist l g) j (Xidx hH l g j)

/-- (5.5): `u_j = -log₂ σ_e(X_{j+1}(P) | Q_j(P))`. -/
def uInfo (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : ℝ :=
  -Real.logb 2 ((∑ q ∈ univ.filter (fun q => (treeOf hH l g).cell j q =
      (treeOf hH l g).cell j (ptOf hH l g) ∧ ((treeOf hH l g).cell (j + 1) q).1 =
        ((treeOf hH l g).cell (j + 1) (ptOf hH l g)).1), (treeOf hH l g).σ q) /
    (treeOf hH l g).mass j (ptOf hH l g))

theorem treeOf_cell (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) (q : {q // q ∈ π.locOf l g}) :
    (treeOf hH l g).cell j q = π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j q.1 := rfl

theorem P_mem_Xcell (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : π.x (π.P g) ∈ Xcell hH l g j := by
  have hg := good_of_flag hH l g
  exact ((π.cellAt_eq_iff (π.rootW_pos hg) (π.rootH_pos hg) j (π.P g) _).1 rfl).1

theorem leafDepth_eq (hH : π.Hyp) (l : ℕ) (g : Φ) :
    leafDepth hH l g =
      π.lvl (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) (good_of_flag hH l g) := rfl

theorem leafMass_eq (hH : π.Hyp) (l : ℕ) (g : Φ) :
    leafMass hH l g =
      π.lmass (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) (good_of_flag hH l g) := rfl

/-- On a selected segment the record is `selRec`. -/
theorem recOf_sel (hH : π.Hyp) (l : ℕ) (g : Φ) (hs : π.selected l g) :
    π.recOf l g = π.selRec (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)
      (good_of_flag hH l g) := by
  unfold recOf stepRec
  rw [if_pos (show π.sel (l + 1) (π.P g) (π.cOf l g) = true from hs), dif_pos (show π.Good (π.hist l g) (π.cOf l g)
    (π.vIdx (hρ (π.hist l g)) (π.cOf l g) (π.P g)) (π.P g) from good_of_flag hH l g)]
  rfl

/-- The record of a regular leaf: depth, the cell `V` of `b₀` further levels, `U = strip ∩ V`, and
the new horizontal cell `X(V)`. -/
theorem recOf_regular (hH : π.Hyp) (l : ℕ) (g : Φ) (hr : Regular hH l g) :
    π.recOf l g =
      { v := π.vOf l g, sel := true,
        lab := .leaf (leafDepth hH l g)
          (π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) (leafDepth hH l g + π.b0) (π.P g)),
        U := π.stripOf l g ∩ π.Vset l (π.hist l g) (π.cOf l g) (π.vOf l g)
          (leafDepth hH l g + π.b0)
          (π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) (leafDepth hH l g + π.b0) (π.P g)),
        X := π.newX l (π.hist l g) (leafDepth hH l g + π.b0)
          (π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) (leafDepth hH l g + π.b0) (π.P g)).1 } := by
  rw [recOf_sel hH l g hr.1]
  unfold selRec
  rw [if_pos (show π.Reg (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)
    (good_of_flag hH l g) from hr.2)]
  rfl

/-- The record of a leaf of information `> CD`: centre and flag, `U` the strip, horizontal cell
unchanged. -/
theorem recOf_over (hH : π.Hyp) (l : ℕ) (g : Φ) (ho : Over hH l g) :
    π.recOf l g =
      { v := π.vOf l g, sel := true,
        lab := .heavy (π.centre (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)
            (good_of_flag hH l g))
          (π.farB l (π.hist l g) (π.cOf l g) (π.vOf l g) (leafDepth hH l g - 1) (π.P g)),
        U := π.stripOf l g, X := hcell (π.hist l g).2 } := by
  rw [recOf_sel hH l g ho.1]
  unfold selRec
  rw [if_neg (show ¬ π.Reg (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)
    (good_of_flag hH l g) from fun hr => absurd hr.2 (not_le.2 ho.2.2)),
    if_pos (show π.lmass (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)
      (good_of_flag hH l g) ≤ 2 ^ (-π.scale l (π.hist l g)) from ho.2.1)]
  rfl

/-! ## The number of records of a segment (hypothesis `hcat` of the bound for `z` in the proof of Lemma 6.1) -/

section Count

theorem tree_mass_zero {X : Type*} [Fintype X] [DecidableEq X] (T : Rectangles.Tree X (ℤ × ℤ)) (x : X) :
    T.mass 0 x = 1 := by
  have : T.node 0 x = univ := by
    ext y; simp only [Rectangles.Tree.mem_node, mem_univ, iff_true]; exact T.root y x
  unfold Rectangles.Tree.mass
  rw [this, T.total]

/-- Distinct pairs (leaf depth, cell `b₀` levels further down) over points with leaf mass at least
`2^{-CD}`: at most `2^{CD} 4^b`. -/
theorem card_leafPairs {X : Type*} [Fintype X] [DecidableEq X] (T : Rectangles.Tree X (ℤ × ℤ))
    (D CD : ℝ) (b : ℕ) (S : Finset X)
    (hm : ∀ x ∈ S, (2 : ℝ) ^ (-CD) ≤ T.mass (T.leafLevel D x) x) :
    ((S.image (fun x => (T.leafLevel D x, T.cell (T.leafLevel D x + b) x))).card : ℝ) ≤
      2 ^ CD * 4 ^ b := by
  set Ls := S.image (T.leaf D)
  have hL : (Ls.card : ℝ) ≤ 2 ^ CD := by
    have hdisj : (Ls : Set (Finset X)).PairwiseDisjoint id := by
      intro L1 hL1 L2 hL2 hne
      obtain ⟨x1, -, rfl⟩ := mem_image.1 hL1
      obtain ⟨x2, -, rfl⟩ := mem_image.1 hL2
      show Disjoint _ _
      exact Rectangles.Tree.leaf_disjoint hne
    have hsum : ∑ L ∈ Ls, ∑ z ∈ L, T.σ z ≤ 1 := by
      calc ∑ L ∈ Ls, ∑ z ∈ L, T.σ z = ∑ z ∈ Ls.biUnion id, T.σ z := (sum_biUnion hdisj).symm
        _ ≤ ∑ z, T.σ z :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => T.nonneg z)
        _ = 1 := T.total
    have hlow : ∀ L ∈ Ls, (2 : ℝ) ^ (-CD) ≤ ∑ z ∈ L, T.σ z := by
      intro L hL
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hL
      exact hm x hx
    have h1 := card_nsmul_le_sum Ls (fun L => ∑ z ∈ L, T.σ z) _ hlow
    rw [nsmul_eq_mul] at h1
    have h2 : (0 : ℝ) < 2 ^ CD := Real.rpow_pos_of_pos (by norm_num) _
    rw [Real.rpow_neg (by norm_num)] at h1
    have h3 : (Ls.card : ℝ) * (2 ^ CD)⁻¹ ≤ 1 := h1.trans hsum
    rwa [← div_eq_mul_inv, div_le_one h2] at h3
  have hsub : S.image (fun x => (T.leafLevel D x, T.cell (T.leafLevel D x + b) x)) ⊆
      Ls.biUnion (fun L => L.image (fun y => (T.leafLevel D y, T.cell (T.leafLevel D y + b) y))) := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    exact mem_biUnion.2 ⟨T.leaf D x, mem_image_of_mem _ hx,
      mem_image_of_mem _ (Rectangles.Tree.self_mem_leaf D x)⟩
  have hP : ∀ L ∈ Ls,
      (L.image (fun y => (T.leafLevel D y, T.cell (T.leafLevel D y + b) y))).card ≤ 4 ^ b := by
    intro L hL
    obtain ⟨x, -, rfl⟩ := mem_image.1 hL
    have e : (T.leaf D x).image (fun y => (T.leafLevel D y, T.cell (T.leafLevel D y + b) y)) =
        ((T.node (T.leafLevel D x) x).image (T.cell (T.leafLevel D x + b))).image
          (fun V => (T.leafLevel D x, V)) := by
      rw [image_image]
      apply image_congr
      intro y hy
      simp only [Function.comp]
      rw [Rectangles.Tree.leafLevel_eq_of_mem hy]
    rw [e]
    exact card_image_le.trans (T.card_image_desc_le _ x b)
  calc ((S.image (fun x => (T.leafLevel D x, T.cell (T.leafLevel D x + b) x))).card : ℝ)
      ≤ ((Ls.biUnion (fun L => L.image
          (fun y => (T.leafLevel D y, T.cell (T.leafLevel D y + b) y)))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ L ∈ Ls, ((L.image
          (fun y => (T.leafLevel D y, T.cell (T.leafLevel D y + b) y))).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ L ∈ Ls, (4 : ℝ) ^ b := sum_le_sum fun L hL => by exact_mod_cast hP L hL
    _ = Ls.card * 4 ^ b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ CD * 4 ^ b := mul_le_mul_of_nonneg_right hL (by positivity)

/-- The centres selected by the parents of the leaves (leaf depth `≥ 1`): fewer than `2^D`. -/
theorem card_centres_lt {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (T : Rectangles.Tree X (ℤ × ℤ)) (D : ℝ) (S : Finset X) (hS : ∀ x ∈ S, 1 ≤ T.leafLevel D x) :
    ((S.image (fun x => T.cen D (T.leafLevel D x - 1) (T.cell (T.leafLevel D x - 1) x))).card : ℝ)
      < 2 ^ D := by
  apply T.card_centers_lt D
  intro c hc
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
  refine ⟨T.leafLevel D x - 1, x, ?_, rfl⟩
  have hlt : T.leafLevel D x - 1 < T.leafLevel D x := by have := hS x hx; omega
  have hns := Rectangles.Tree.not_stops_of_lt hlt
  unfold Rectangles.Tree.Stops at hns
  rw [not_or, not_le] at hns
  exact hns.1

variable (π)

/-- The record of an unselected segment. -/
def recUnsel (h : C × List (SegRec N)) (c : C) (v : ℤ) : SegRec N :=
  { v := v, sel := false, lab := .none, U := π.strip (hρ h) c v, X := hcell h.2 }

/-- The record of a regular leaf, from its depth and the cell `b₀` levels further down. -/
def recReg (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (a : ℕ × (ℤ × ℤ)) : SegRec N :=
  { v := v, sel := true, lab := .leaf a.1 a.2,
    U := π.strip (hρ h) c v ∩ π.Vset l h c v (a.1 + π.b0) a.2,
    X := π.newX l h (a.1 + π.b0) a.2.1 }

/-- The record of a leaf of information `> CD`, from the centre and the flag. -/
def recOver (h : C × List (SegRec N)) (c : C) (v : ℤ) (a : Fin N × Bool) : SegRec N :=
  { v := v, sel := true, lab := .heavy a.1 a.2, U := π.strip (hρ h) c v, X := hcell h.2 }

/-- The record of a heavy singleton. -/
def recSingle (h : C × List (SegRec N)) (c : C) (v : ℤ) : SegRec N :=
  { v := v, sel := true, lab := .single, U := π.strip (hρ h) c v, X := hcell h.2 }

theorem recOf_unsel (l : ℕ) (g : Φ) (hs : ¬ π.selected l g) :
    π.recOf l g = π.recUnsel (π.hist l g) (π.cOf l g) (π.vOf l g) := by
  unfold recOf stepRec
  rw [if_neg (show ¬ π.sel (l + 1) (π.P g) (π.cOf l g) = true from hs)]
  rfl

theorem selRec_congr (prev : Fin N → C → List (SegRec N)) (l : ℕ) {h h' : C × List (SegRec N)}
    {c c' : C} {v v' : ℤ} {p : Fin N} (hg : π.Good h c v p) (hg' : π.Good h' c' v' p)
    (e1 : h = h') (e2 : c = c') (e3 : v = v') :
    π.selRec prev l h c v p hg = π.selRec prev l h' c' v' p hg' := by
  subst e1 e2 e3; rfl

/-- The scale `D` of segment `l+1` is at most `δK`. -/
theorem Dsc_le (hδ : 0 < π.δK) (l : ℕ) (g : Φ) : π.Dsc l g ≤ π.δK := Rectangles.Dh_le hδ _

theorem Dsc_nonneg (hδ : 0 ≤ π.δK) (l : ℕ) (g : Φ) : 0 ≤ π.Dsc l g := by
  unfold Dsc scale Rectangles.Dh; positivity

/-- The category exponent `cz_l = C D_l + 2(b₀+1)` of the bound for `z` in the proof of Lemma 6.1. -/
def cz (l : ℕ) (g : Φ) : ℝ := π.Cc * π.Dsc l g + 2 * ((π.b0 : ℝ) + 1)

/-- `hczm` of `Rectangles.SegModel.path_end`. -/
theorem cz_meas (l : ℕ) (g g' : Φ) (h : π.model.obs (3 * l + 2) g = π.model.obs (3 * l + 2) g') :
    π.cz l g = π.cz l g' := by
  have := ((π.obs32_eq l g g').1 h).1
  unfold cz Dsc
  rw [this]

variable {π}

/-- **`hcat` of `Rectangles.SegModel.path_end`**: given the history, the end cell and the strip of
segment `l+1`, flags with distinct records number at most `2^{C D + 2(b₀+1)}`: one unselected
record, at most `2^{CD} 4^{b₀}` regular leaves with their cells `b₀` levels down, fewer than
`2^D` centres with the flag, and one heavy singleton class (`Rectangles.categories_le`). -/
theorem card_records (hH : π.Hyp) (hδ : 0 ≤ π.δK) (hC : 1 ≤ π.Cc) (hb : 1 ≤ π.b0) (l : ℕ)
    (g : Φ) (T : Finset Φ)
    (hT : ∀ g' ∈ T, π.model.obs (3 * l + 2) g' = π.model.obs (3 * l + 2) g)
    (hinj : Set.InjOn (π.model.obs (3 * l + 2 + 1)) T) :
    (T.card : ℝ) ≤ 2 ^ π.cz l g := by
  have hg0 := good_of_flag hH l g
  -- the tree of the segment (the same for every root point)
  set T0 := π.tree (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) hg0 with hT0
  set D := π.scale l (π.hist l g) with hD
  have hD0 : 0 ≤ D := π.Dsc_nonneg hδ l g
  let X := {q // q ∈ π.locSet (π.hist l g) (π.cOf l g) (π.vOf l g)}
  have : Nonempty X := ⟨⟨π.P g, hg0.1⟩⟩
  let gq : ∀ q : X, π.Good (π.hist l g) (π.cOf l g) (π.vOf l g) q.1 := fun q => ⟨q.2, hg0.2⟩
  let recq : X → SegRec N := fun q =>
    π.selRec (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) q.1 (gq q)
  let RS : Finset (SegRec N) :=
    insert (π.recUnsel (π.hist l g) (π.cOf l g) (π.vOf l g)) (univ.image recq)
  -- every record of a flag of `T` lies in `RS`
  have hmem : ∀ g' ∈ T, π.recOf l g' ∈ RS := by
    intro g' hg'
    obtain ⟨h1, h2, h3⟩ := (π.obs32_eq l g' g).1 (hT g' hg')
    by_cases hs : π.selected l g'
    · rw [recOf_sel hH l g' hs]
      apply mem_insert_of_mem
      have hp : π.P g' ∈ π.locSet (π.hist l g) (π.cOf l g) (π.vOf l g) := by
        have := (good_of_flag hH l g').1
        rwa [h1, h2, h3] at this
      exact mem_image.2 ⟨⟨π.P g', hp⟩, mem_univ _,
        π.selRec_congr _ l _ _ h1.symm h2.symm h3.symm⟩
    · rw [π.recOf_unsel l g' hs, h1, h2, h3]
      exact mem_insert_self _ _
  -- records determine the next history
  have hrinj : Set.InjOn (π.recOf l) T := by
    intro a ha b hb hab
    apply hinj ha hb
    show π.obs (3 * l + 2 + 1) a = π.obs (3 * l + 2 + 1) b
    rw [show 3 * l + 2 + 1 = 3 * (l + 1) by ring]
    apply (π.obs3_eq (l + 1) a b).2
    rw [π.hist_succ, π.hist_succ, hab]
    obtain ⟨h1, h2, -⟩ := (π.obs32_eq l a g).1 (hT a ha)
    obtain ⟨h1', h2', -⟩ := (π.obs32_eq l b g).1 (hT b hb)
    rw [h1, h2, h1', h2']
  have hTRS : T.card ≤ RS.card := card_le_card_of_injOn (π.recOf l) hmem hrinj
  -- the three kinds of selected records
  let lv : X → ℕ := fun q => T0.leafLevel D q
  let SReg := univ.filter fun q : X =>
    π.Reg (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) q.1 (gq q)
  let SOver := univ.filter fun q : X =>
    ¬ π.Reg (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) q.1 (gq q) ∧
      T0.mass (lv q) q ≤ 2 ^ (-D)
  let pairq : X → ℕ × (ℤ × ℤ) := fun q => (lv q, T0.cell (lv q + π.b0) q)
  let cenX : X → X := fun q => T0.cen D (lv q - 1) (T0.cell (lv q - 1) q)
  let A' := (SReg.image pairq).image (π.recReg l (π.hist l g) (π.cOf l g) (π.vOf l g))
  let B' := ((SOver.image cenX) ×ˢ (univ : Finset Bool)).image
    (fun a => π.recOver (π.hist l g) (π.cOf l g) (π.vOf l g) (a.1.1, a.2))
  let rS := π.recSingle (π.hist l g) (π.cOf l g) (π.vOf l g)
  have hsub : univ.image recq ⊆ A' ∪ B' ∪ {rS} := by
    intro r hr
    obtain ⟨q, -, rfl⟩ := mem_image.1 hr
    by_cases hreg : π.Reg (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) q.1 (gq q)
    · apply mem_union_left; apply mem_union_left
      refine mem_image.2 ⟨pairq q, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hreg⟩), ?_⟩
      show _ = π.selRec (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) q.1 (gq q)
      unfold selRec
      rw [if_pos hreg]
      rfl
    · by_cases hle : T0.mass (lv q) q ≤ 2 ^ (-D)
      · apply mem_union_left; apply mem_union_right
        refine mem_image.2 ⟨(cenX q, π.farB l (π.hist l g) (π.cOf l g) (π.vOf l g) (lv q - 1) q.1),
          mem_product.2 ⟨mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hreg, hle⟩), mem_univ _⟩, ?_⟩
        show _ = π.selRec (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) q.1 (gq q)
        unfold selRec
        rw [if_neg hreg, if_pos (show π.lmass (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) q.1
          (gq q) ≤ 2 ^ (-π.scale l (π.hist l g)) from hle)]
        rfl
      · apply mem_union_right
        rw [mem_singleton]
        show π.selRec (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) q.1 (gq q) = _
        unfold selRec
        rw [if_neg hreg, if_neg (show ¬ π.lmass (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g)
          q.1 (gq q) ≤ 2 ^ (-π.scale l (π.hist l g)) from hle)]
        rfl
  -- counts
  have hA : (A'.card : ℝ) ≤ 2 ^ (π.Cc * D) * 4 ^ π.b0 := by
    have h1 : A'.card ≤ (SReg.image pairq).card := card_image_le
    have h2 := card_leafPairs T0 D (π.Cc * D) π.b0 SReg (fun q hq => (mem_filter.1 hq).2.2)
    exact le_trans (by exact_mod_cast h1) h2
  have hB : (B'.card : ℝ) ≤ 2 * 2 ^ D := by
    have h1 : B'.card ≤ (SOver.image cenX).card * 2 := by
      refine card_image_le.trans (le_of_eq ?_)
      rw [card_product, card_univ, Fintype.card_bool]
    have hlv : ∀ q ∈ SOver, 1 ≤ T0.leafLevel D q := by
      intro q hq
      obtain ⟨-, hnr, hle⟩ := mem_filter.1 hq
      by_contra h0
      have h00 : T0.leafLevel D q = 0 := by omega
      have hm1 : T0.mass (lv q) q = 1 := by
        show T0.mass (T0.leafLevel D q) q = 1
        rw [h00]; exact tree_mass_zero T0 q
      apply hnr
      refine ⟨hle, ?_⟩
      show 2 ^ (-(π.Cc * D)) ≤ T0.mass (lv q) q
      rw [hm1]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
    have h2 := card_centres_lt T0 D SOver hlv
    have h3 : ((B'.card : ℕ) : ℝ) ≤ ((SOver.image cenX).card : ℝ) * 2 := by exact_mod_cast h1
    linarith
  have hS1 : (({rS} : Finset (SegRec N)).card : ℝ) ≤ 1 := by simp
  have hRS : (RS.card : ℝ) ≤ 1 + 2 ^ (π.Cc * D) * 4 ^ π.b0 + 2 * 2 ^ D + 1 := by
    have e1 : RS.card ≤ (univ.image recq).card + 1 := card_insert_le _ _
    have e2 : (univ.image recq).card ≤ (A' ∪ B' ∪ {rS}).card := card_le_card hsub
    have e3 := card_union_le (A' ∪ B') {rS}
    have e4 := card_union_le A' B'
    have : (RS.card : ℝ) ≤ A'.card + B'.card +
        (({rS} : Finset (SegRec N)).card : ℝ) + 1 := by
      exact_mod_cast e1.trans (Nat.add_le_add_right (e2.trans (e3.trans
        (Nat.add_le_add_right e4 _))) 1)
    linarith
  have hcat := Rectangles.categories_le π.Cc D π.b0 hC hD0 hb
  calc (T.card : ℝ) ≤ RS.card := by exact_mod_cast hTRS
    _ ≤ 1 + 2 ^ (π.Cc * D) * 4 ^ π.b0 + 2 * 2 ^ D + 1 := hRS
    _ ≤ 2 ^ (π.Cc * D + 2 * ((π.b0 : ℝ) + 1)) := hcat
    _ = 2 ^ π.cz l g := rfl

end Count

end Proc

end Process
end Halving
