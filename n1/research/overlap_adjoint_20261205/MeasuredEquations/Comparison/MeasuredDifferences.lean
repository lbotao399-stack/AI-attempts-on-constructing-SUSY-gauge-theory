import Mathlib.Algebra.Group.Hom.Basic

/-! A current difference on the input test and on the resulting test.
The intermediate space can have a different list of variables. All maps
include any prescribed spin transitions at a shifted point. -/

namespace XuGap.MeasuredWard

variable {I X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- The sign convention is the input difference minus the output difference. -/
def placement (u : X →+ X) (v : Y →+ Y) (B : X → Y) (x : X) : Y :=
  B (u x) - v (B x)

/-- In particular, the incidence at the mask acts on the result of B. -/
theorem placement_comp (u : X →+ X) (v : Y →+ Y) (w : Z →+ Z)
    (G : Y →+ Z) (B : X → Y) (x : X) :
    placement u w (G ∘ B) x =
      G (placement u v B x) + placement v w G (B x) := by
  simp only [placement, Function.comp_apply, map_sub]
  rw [sub_add_sub_cancel]

variable (R P : I → Y →+ Y) (u : I → X →+ X) (v : I → Y →+ Y)

/-- Expand all residual and current choices in the original slot order. -/
def splitRows : List I → (X → Y) → X → Y
  | [], B => B
  | i :: is, B => fun x =>
    R i (splitRows is B x) - P i (splitRows is (v i ∘ B) x)
      + P i (splitRows is (B ∘ u i) x)

/-- Group the terms according to the slots still occupied by a literal. -/
def placedRows : List I → (X → Y) → X → Y
  | [], B => B
  | i :: is, B => fun x =>
    R i (placedRows is B x) + P i (placedRows is (placement (u i) (v i) B) x)

theorem placed_sub (is : List I) (B D : X → Y) (x : X) :
    placedRows R P u v is (fun y => B y - D y) x =
      placedRows R P u v is B x - placedRows R P u v is D x := by
  induction is generalizing B D with
  | nil => rfl
  | cons i is ih =>
    have h : placement (u i) (v i) (fun y => B y - D y) =
        fun y => placement (u i) (v i) B y - placement (u i) (v i) D y := by
      funext y
      simp only [placement, map_sub]
      exact sub_sub_sub_comm _ _ _ _
    simp only [placedRows, h, ih, map_sub]
    exact sub_add_sub_comm _ _ _ _

theorem placed_zero (is : List I) (x : X) :
    placedRows R P u v is (fun _ => 0) x = 0 := by
  simpa using placed_sub R P u v is (fun _ => 0) (fun _ => 0) x

theorem all_placements (is : List I) (B : X → Y) (x : X) :
    splitRows R P u v is B x = placedRows R P u v is B x := by
  induction is generalizing B with
  | nil => rfl
  | cons i is ih =>
    simp only [splitRows, ih, placedRows]
    have h : placement (u i) (v i) B =
        fun y => (B ∘ u i) y - (v i ∘ B) y := rfl
    rw [h, placed_sub, map_sub, sub_add_eq_add_sub, add_sub_assoc]

/-- When the marked term commutes with the difference of this occurrence,
only its literal remains, regardless of the other placements. -/
theorem untouched_head (i : I) (is : List I) (B : X → Y)
    (h : ∀ x, B (u i x) = v i (B x)) (x : X) :
    splitRows R P u v (i :: is) B x = R i (splitRows R P u v is B x) := by
  have hz : placement (u i) (v i) B = fun _ => 0 := by
    funext y
    rw [placement, h, sub_self]
  simp only [all_placements, placedRows, hz, placed_zero, map_zero, add_zero]

#print axioms placement_comp
#print axioms placed_sub
#print axioms placed_zero
#print axioms all_placements
#print axioms untouched_head

end XuGap.MeasuredWard
