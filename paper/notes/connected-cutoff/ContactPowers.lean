import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Ring

/-! # Coincident powers of the three-colour chiral bilinear

Only the three colour pairs need to commute. The ambient ring can be the
full Grassmann algebra. The subring they generate is commutative.
-/
namespace Paper.Occupied

private theorem contact_powers_comm {S : Type*} [CommRing S] (X Y Z : S)
    (hX : X^2 = 0) (hY : Y^2 = 0) (hZ : Z^2 = 0) :
    let B := 2*(X+Y+Z)-6
    8*((X-1)*(Y-1)+(X-1)*(Z-1)+(Y-1)*(Z-1)) = B^2+4*B+12 ∧
    48*((X-1)*(Y-1)*(Z-1)) = B^3+12*B^2+60*B+96 ∧
    (2*(X+Y+Z))^4 = 0 := by
  have h₂ : (2*(X+Y+Z))^2 = 8*(X*Y+X*Z+Y*Z) := by
    calc
      _ = 8*(X*Y+X*Z+Y*Z) + 4*(X^2+Y^2+Z^2) := by ring
      _ = _ := by rw [hX,hY,hZ]; ring
  have h₃ : (2*(X+Y+Z))^3 = 48*(X*Y*Z) := by
    rw [pow_succ,h₂]
    calc
      _ = 48*(X*Y*Z) + 16*(X^2*(Y+Z)+Y^2*(X+Z)+Z^2*(X+Y)) := by ring
      _ = _ := by rw [hX,hY,hZ]; ring
  dsimp only
  refine ⟨?_,?_,?_⟩
  · calc
      _ = 8*(X*Y+X*Z+Y*Z) - 8*(2*(X+Y+Z)) + 24 := by ring
      _ = _ := by rw [← h₂]; ring
  · calc
      _ = 48*(X*Y*Z) - 6*(8*(X*Y+X*Z+Y*Z)) + 24*(2*(X+Y+Z)) - 48 := by ring
      _ = _ := by rw [← h₃,← h₂]; ring
  · rw [pow_succ,h₃]
    calc
      _ = 96*(X^2*Y*Z+X*Y^2*Z+X*Y*Z^2) := by ring
      _ = _ := by rw [hX,hY,hZ]; ring

variable {R : Type*} [Ring R] (X Y Z : R)
    (hXY : Commute X Y) (hXZ : Commute X Z) (hYZ : Commute Y Z)
    (hX : X^2 = 0) (hY : Y^2 = 0) (hZ : Z^2 = 0)
include hXY hXZ hYZ hX hY hZ

open scoped IsMulCommutative in
theorem contact_powers :
    let B := 2*(X+Y+Z)-6
    8*((X-1)*(Y-1)+(X-1)*(Z-1)+(Y-1)*(Z-1)) = B^2+4*B+12 ∧
    48*((X-1)*(Y-1)*(Z-1)) = B^3+12*B^2+60*B+96 ∧
    (2*(X+Y+Z))^4 = 0 := by
  let S := Subring.closure ({X,Y,Z} : Set R)
  letI : IsMulCommutative S := by
    apply Subring.isMulCommutative_closure
    intro x hx y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | rfl | exact hXY.eq | exact hXY.symm.eq | exact hXZ.eq | exact hXZ.symm.eq |
        exact hYZ.eq | exact hYZ.symm.eq
  let x : S := ⟨X,Subring.subset_closure (by simp)⟩
  let y : S := ⟨Y,Subring.subset_closure (by simp)⟩
  let z : S := ⟨Z,Subring.subset_closure (by simp)⟩
  obtain ⟨h₂,h₃,h₄⟩ := contact_powers_comm x y z
    (Subtype.ext hX) (Subtype.ext hY) (Subtype.ext hZ)
  exact ⟨congrArg S.subtype h₂,congrArg S.subtype h₃,congrArg S.subtype h₄⟩

theorem contact_square :
    let B := 2*(X+Y+Z)-6
    8*((X-1)*(Y-1)+(X-1)*(Z-1)+(Y-1)*(Z-1)) = B^2+4*B+12 :=
  (contact_powers X Y Z hXY hXZ hYZ hX hY hZ).1

theorem contact_cube :
    let B := 2*(X+Y+Z)-6
    48*((X-1)*(Y-1)*(Z-1)) = B^3+12*B^2+60*B+96 :=
  (contact_powers X Y Z hXY hXZ hYZ hX hY hZ).2.1

theorem contact_fourth : (2*(X+Y+Z))^4 = 0 :=
  (contact_powers X Y Z hXY hXZ hYZ hX hY hZ).2.2

end Paper.Occupied
