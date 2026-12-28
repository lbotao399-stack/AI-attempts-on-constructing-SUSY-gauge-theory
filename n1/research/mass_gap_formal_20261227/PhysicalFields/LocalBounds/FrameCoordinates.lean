import LocalBounds.FrameFirst

/-!
# Pauli conversion for the actual spatial and null generators

The two rows of a vector use the inverse of XuGap.bispinor. The
positive time component of the null vector uses ray_real, including
the complex-conjugate undotted spinor.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} (F : FZ S)
    {z p : Z}
local notation "EndD" => Module.End ℂ D

def Compose.spinCharge (S : Superalgebra D) (z : Z) := z.1 • S.bar 0 + z.2 • S.bar 1

def Compose.vectorGenerator (S : Superalgebra D) (w : Spacetime) :=
  ∑ i, (w i : ℂ) • S.P i

def Compose.rowGenerator (S : Superalgebra D) (i : Fin 2) (y : Z) :=
  y.1 • bispinor S.P i 0 + y.2 • bispinor S.P i 1

def Compose.firstRow (w : Spacetime) : Z :=
  (((w 0 : ℂ) + w 3)/2, ((w 1 : ℂ) + Complex.I * (w 2 : ℂ))/2)

def Compose.secondRow (w : Spacetime) : Z :=
  (((w 1 : ℂ) - Complex.I * (w 2 : ℂ))/2, ((w 0 : ℂ) - w 3)/2)

theorem Compose.spin_charge (S : Superalgebra D) (p : Z) (b : Bool) (X : EndD) :
    spinVariation S p b X = rotatedAction (spinCharge S p) b X := by
  cases b <;> simp only [spinVariation,spinCharge,Superalgebra.dotted,rotatedAction,
    LinearMap.add_apply,LinearMap.smul_apply,gradedAction_even,gradedAction_odd,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm] <;> module

theorem Compose.row_derivative (S : Superalgebra D) (i : Fin 2) (y : Z) (X : EndD) :
    spinDerivative S i y X = translationAction (rowGenerator S i y) X := by
  simp only [spinDerivative,rowGenerator,Superalgebra.deriv,translationAction,LinearMap.add_apply,
    LinearMap.smul_apply,gradedAction_even,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  module

theorem Compose.vector_row (S : Superalgebra D) (w : Spacetime) :
    vectorGenerator S w = rowGenerator S 0 (firstRow w) + rowGenerator S 1 (secondRow w) := by
  simp [vectorGenerator,Fin.sum_univ_four,rowGenerator,bispinor,firstRow,secondRow]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

theorem Compose.null_row (S : Superalgebra D) (z : Z) :
    vectorGenerator S (direction z) =
      conj z.1 • rowGenerator S 0 z + conj z.2 • rowGenerator S 1 z := by
  simp only [vectorGenerator,direction,ray_real,Fin.sum_univ_four]
  simp [ray,symbol,bar,UniformGradient.axis,EuclideanSpace.single_apply,rowGenerator,bispinor]
  module

theorem Compose.vector_action (S : Superalgebra D) (w : Spacetime) (X : EndD) :
    translationAction (vectorGenerator S w) X =
      spinDerivative S 0 (firstRow w) X + spinDerivative S 1 (secondRow w) X := by
  rw [vector_row,row_derivative,row_derivative]
  simp only [translationAction,LinearMap.smul_apply,gradedAction_even,add_mul,mul_add]
  module

theorem Compose.null_action (S : Superalgebra D) (z : Z) (X : EndD) :
    translationAction (vectorGenerator S (direction z)) X = nullDerivative S z X := by
  rw [null_row,nullDerivative,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    row_derivative,row_derivative]
  simp only [translationAction,LinearMap.smul_apply,gradedAction_even,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  module

#print axioms XuGap.Compose.spin_charge
#print axioms XuGap.Compose.row_derivative
#print axioms XuGap.Compose.vector_row
#print axioms XuGap.Compose.null_row
#print axioms XuGap.Compose.vector_action
#print axioms XuGap.Compose.null_action
end XuGap
