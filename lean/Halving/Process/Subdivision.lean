module

public import Halving.Packing

@[expose] public section

noncomputable section

open Classical Finset

namespace Halving

namespace Rectangles.Tree

variable {X C : Type} [Fintype X] [DecidableEq X] [DecidableEq C] (T : Tree X C)

def toGrid : Grid X C := ⟨T.σ, T.cell⟩

theorem grid_leafLevel (D : ℝ) (x : X) : T.toGrid.leafLevel D x = T.leafLevel D x := by
  change sInf {j | T.Stops D j x} = Nat.find (T.exists_stops D x)
  exact le_antisymm (Nat.sInf_le (Nat.find_spec (T.exists_stops D x)))
    (Nat.find_min' _ (Nat.sInf_mem (T.exists_stops D x)))

theorem grid_singDepth : T.toGrid.singDepth = T.singDepth := by
  change sInf {j | ∀ x, (T.node j x).card ≤ 1} = Nat.find T.exists_singleton_level
  exact le_antisymm (Nat.sInf_le (Nat.find_spec T.exists_singleton_level))
    (Nat.find_min' _ (Nat.sInf_mem T.exists_singleton_level))

theorem grid_walk (D : ℝ) (k j : ℕ) (a : C) :
    T.toGrid.walkTipFuel D k j a = T.walkTipFuel D k j a := by
  induction k generalizing j a with
  | zero => rfl
  | succ k ih =>
    rw [Grid.walkTipFuel, walkTipFuel]
    change (if T.NonTermHeavy D j a then T.toGrid.walkTipFuel D k (j + 1) (T.heavyChild D j a)
            else (j, a)) = _
    rw [ih]

theorem grid_cen [Nonempty X] (D : ℝ) (j : ℕ) (a : C) : T.toGrid.cen D j a = T.cen D j a := by
  unfold Grid.cen Grid.tipCell
  rw [T.grid_singDepth, T.grid_walk]
  rfl

end Rectangles.Tree

namespace Process.Proc

variable {N : ℕ} {Φ C : Type} [Fintype Φ] [DecidableEq C] (π : Proc N Φ C)

def subdivision : Subdivision N Φ C where
  toParams := π.toParams
  x := π.x
  y := π.y
  μ := π.μ
  P := π.P
  S := π.S
  cell := π.cell
  parent := π.parent
  sc := π.sc
  wc := π.wc
  sel := π.sel
  θ := π.θ

section

variable (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (p : Fin N) (hg : π.Good h c v p)

theorem subdivision_lvl : π.subdivision.lvl prev l h c v p hg = π.lvl prev l h c v p hg :=
  (π.tree prev l h c v p hg).grid_leafLevel (π.scale l h) ⟨p, hg.1⟩

theorem subdivision_lmass : π.subdivision.lmass prev l h c v p hg = π.lmass prev l h c v p hg := by
  unfold Subdivision.lmass
  rw [π.subdivision_lvl]
  rfl

theorem subdivision_centre : π.subdivision.centre prev l h c v p hg = π.centre prev l h c v p hg := by
  let _ : Nonempty {q // q ∈ π.locSet h c v} := ⟨⟨p, hg.1⟩⟩
  unfold Subdivision.centre
  rw [π.subdivision_lvl]
  let T := π.tree prev l h c v p hg
  let j := π.lvl prev l h c v p hg - 1
  exact congrArg Subtype.val (T.grid_cen (π.scale l h) j (T.cell j ⟨p, hg.1⟩))

theorem subdivision_selRec : π.subdivision.selRec prev l h c v p hg = π.selRec prev l h c v p hg := by
  unfold Subdivision.selRec Subdivision.Reg
  rw [π.subdivision_lmass, π.subdivision_lvl, π.subdivision_centre]
  rfl

theorem subdivision_stepRec : π.subdivision.stepRec l prev h p c = π.stepRec l prev h p c := by
  unfold Subdivision.stepRec stepRec
  by_cases hp : π.Good h c (π.vIdx (hρ h) c p) p
  · rw [dite_eq_left (show π.subdivision.Good h c (π.subdivision.vIdx (hρ h) c p) p from hp),
      dite_eq_left hp]
    exact ite_congr rfl (fun _ => π.subdivision_selRec prev l h c _ p hp) (fun _ => rfl)
  · rw [dite_eq_right (show ¬π.subdivision.Good h c (π.subdivision.vIdx (hρ h) c p) p from hp),
      dite_eq_right hp]
    rfl

end

theorem subdivision_RecF (l : ℕ) : π.subdivision.RecF l = π.RecF l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    funext p c
    rw [Subdivision.RecF, RecF_succ, ih]
    dsimp only
    rw [π.subdivision_stepRec]
    rfl

variable {π}

theorem subdivision_information (hH : π.Hyp) (l : ℕ) (g : Φ) :
    π.subdivision.information l g =
      if Regular hH l g then ∑ j ∈ range (leafDepth hH l g), uInfo hH l g j else 0 := by
  have hg := good_of_flag hH l g
  unfold Subdivision.information Subdivision.vOf Subdivision.hist
  rw [π.subdivision_RecF]
  change π.subdivision.informationAt (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) = _
  unfold Subdivision.informationAt
  rw [dite_eq_left (show π.subdivision.Good (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) from hg)]
  unfold Subdivision.Reg
  rw [π.subdivision_lmass, π.subdivision_lvl]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem subdivision_Hsum (hH : π.Hyp) (n : ℕ) : π.subdivision.Hsum n = Packing.Hsum hH n := by
  unfold Subdivision.Hsum Packing.Hsum Packing.Ex
  refine Finset.sum_congr rfl fun g _ => congrArg (π.μ g * ·) ?_
  exact Finset.sum_congr rfl (fun l _ => subdivision_information hH l g)

end Process.Proc
end Halving
