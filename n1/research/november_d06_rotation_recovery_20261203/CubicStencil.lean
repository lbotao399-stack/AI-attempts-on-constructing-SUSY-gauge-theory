import PfaffianAlternation

/-!
The colour contraction for coherent spin polarization reduces to a
six-mode Pfaffian. Coefficients in the finite algebra checks are integers;
rational data are recovered by clearing homogeneous denominators.
-/
namespace CubicStencil

inductive Colour where
  | r | g | b
  deriving DecidableEq

inductive EndMode where
  | source (c : Colour)
  | sink (c : Colour)

open Colour EndMode

def cross (s : Int) (h : Colour → Colour → Int) : EndMode → EndMode → Int
  | source a, sink c => s * h a c
  | sink a, source c => -(s * h c a)
  | _, _ => 0

def det3 (h : Colour → Colour → Int) : Int :=
    h r r * (h g g * h b b - h g b * h b g)
  - h r g * (h g r * h b b - h g b * h b r)
  + h r b * (h g r * h b g - h g g * h b r)

/-- Three ordered legs at each end. All within-end pairs vanish and the
    cross block is a spin matrix element times the colour transporter. -/
theorem singletWick (s : Int) (h : Colour → Colour → Int) :
    WardPfaffianContact.pf (cross s h) 3
      [source r, source g, source b, sink r, sink g, sink b] =
      -(s^3 * det3 h) := by
  rw [PfaffianAlternation.matches_pruned]
  simp [PfaffianAlternation.pfList, PfaffianAlternation.removeSigned, cross,
    det3, Int.pow_succ, Int.mul_add, Int.add_mul, Int.sub_eq_add_neg,
    Int.mul_neg, Int.neg_mul, Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
  <;> omega

/-- The lattice sum of the axis gamma cubes minus the cube of the rotated
    gamma matrix, on a tensor cube of a polarized state. The variables are
    integer numerators for expectation values U,V and rotation entries C,S.
    D is the common rotation denominator. Multiply through by D^3. -/
def angularNumerator (c s d u v : Int) : Int :=
  d^2 * (c*u^3 + s*v^3) - (c*u + s*v)^3

theorem polarizedDiscrepancy (c s d : Int) :
    angularNumerator c s d 1 0 = c * (d^2 - c^2) := by
  simp [angularNumerator, Int.mul_sub, Int.pow_succ, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm]

/-- Restrict two Euclidean Clifford generators to the plane spanned by a
    positive eigenvector of γ₁ and its γ₂ image. Basis `false` is the
    positive eigenvector. Both matrices are symmetric involutions. -/
def g1 (i j : Bool) : Int :=
  if i = j then (if i then -1 else 1) else 0

def g2 (i j : Bool) : Int := if i = j then 0 else 1

def mm (a b : Bool → Bool → Int) (i j : Bool) : Int :=
  a i false * b false j + a i true * b true j

theorem cliffordPlane (i j : Bool) :
    mm g1 g1 i j = (if i = j then 1 else 0) ∧
    mm g2 g2 i j = (if i = j then 1 else 0) ∧
    mm g1 g2 i j = -mm g2 g1 i j := by
  cases i <;> cases j <;> decide

def cubeEntry (a : Bool → Bool → Int) (i j : Bool × Bool × Bool) : Int :=
  a i.1 j.1 * a i.2.1 j.2.1 * a i.2.2 j.2.2

/-- An entry on the symmetric tensor cube itself, with all denominators
    cleared. This comparison uses a rank-one coherent polarization. -/
theorem cubeEntryDefect (c s d : Int) :
    let u := (false, false, false)
    d^2 * (c * cubeEntry g1 u u + s * cubeEntry g2 u u) -
      cubeEntry (fun i j => c*g1 i j + s*g2 i j) u u =
    c * (d^2 - c^2) := by
  simp [cubeEntry, g1, g2, Int.mul_sub, Int.pow_succ, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm]

/-- The 3-4-5 rotation is a unit rotation after dividing by five;
    the angular discrepancy is 48/125, or 12/125 for the
    nearest-neighbour odd stencil with coefficient one quarter. -/
theorem rationalRotationWitness :
    (3 : Int)^2 + 4^2 = 5^2 ∧
    angularNumerator 3 4 5 1 0 = 48 ∧
    angularNumerator 3 4 5 1 0 = 4 * 12 ∧ (5 : Int)^3 = 125 := by
  decide

#print axioms singletWick
#print axioms polarizedDiscrepancy
#print axioms cliffordPlane
#print axioms cubeEntryDefect
#print axioms rationalRotationWitness

end CubicStencil
