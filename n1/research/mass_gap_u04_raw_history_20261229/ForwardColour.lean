import XuGap.ForwardWalk
import XuGap.ActualU1AdjointAlgebraU01

/-!
# The signed adjoint transporter is unitary on each route
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1AdjointAlgebraU01
namespace XuGap.Forward

variable {k : ℕ}

def colour (p : Route k) (U : Config k) : Mat3 :=
  (seam p : ℂ) • adMatrix (holonomy p U)

theorem colour_apply (p : Route k) (U : Config k) (a b : Fin 3) :
    colour p U a b = (signedColour p a b U : ℂ) := by
  simp [colour,adMatrix,signedColour]

theorem colour_join (p q : Route k) (U : Config k) :
    colour (p ++ q) U = colour p U * colour q U := by
  rw [colour,colour,colour,seam_join,holonomy_join,adjoint_mul,Complex.ofReal_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem colour_flip (p : Route k) (U : Config k) :
    colour (reverseRoute p) U = star (colour p U) := by
  rw [colour,colour,seam_flip,holonomy_flip,adjoint_inverse,star_smul]
  simp

theorem colour_unitary (p : Route k) (U : Config k) :
    star (colour p U) * colour p U = 1 ∧ colour p U * star (colour p U) = 1 := by
  have h : (seam p : ℂ) * seam p = 1 := by
    rw [← Complex.ofReal_mul,seam_square,Complex.ofReal_one]
  rw [← colour_flip,colour,colour,seam_flip,holonomy_flip,adjoint_inverse]
  constructor
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,one_smul,adjoint_unitaryL]
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,one_smul,adjoint_unitaryR]

variable [NeZero k] {x y : Site k} {p : Route k}

theorem Walk.colour_gauge (h : Walk x y p) (g : Site k → SU2) (U : Config k) :
    colour p (rotate g U) = adMatrix (g x) * colour p U * star (adMatrix (g y)) := by
  rw [colour,colour,h.gauge,adjoint_mul,adjoint_mul,adjoint_inverse,
    Matrix.mul_smul,Matrix.smul_mul]

theorem Walk.intertwines (h : Walk x y p) (g : Site k → SU2) (U : Config k) :
    colour p (rotate g U) * adMatrix (g y) = adMatrix (g x) * colour p U := by
  rw [h.colour_gauge,Matrix.mul_assoc,adjoint_unitaryL,Matrix.mul_one]

#print axioms XuGap.Forward.colour
#print axioms XuGap.Forward.colour_apply
#print axioms XuGap.Forward.colour_join
#print axioms XuGap.Forward.colour_flip
#print axioms XuGap.Forward.colour_unitary
#print axioms XuGap.Forward.Walk.colour_gauge
#print axioms XuGap.Forward.Walk.intertwines

end XuGap.Forward
