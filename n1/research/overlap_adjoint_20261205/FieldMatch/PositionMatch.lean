import FieldRotations
import LocalBounds.AxisOffset
import LocalBounds.AxisEigen

/-!
# The spin lift of the test pullback

The physical tests transform by the adjoint matrix on the left.
The corresponding action on the undotted column of the strict point
multiplet is therefore the inverse transpose.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

theorem pauli_ray (u : WeylPair) (i j : Fin 2) :
    pauli (coordinates (spinRay u)) i j = 2 * conj (u i) * u j := by
  change pauli ![Complex.normSq (u 0) + Complex.normSq (u 1),
    2*(u 1*conj (u 0)).re, -2*(u 1*conj (u 0)).im,
    Complex.normSq (u 0) - Complex.normSq (u 1)] i j = _
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

theorem ray_pull (h : SL2) (u : WeylPair) :
    spinTest h (coordinates (spinRay u)) =
      coordinates (spinRay ((h:Mat2)ᵀ.mulVecLin u)) := by
  apply pauli_injective
  rw [pauli_test]
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two,pauli_ray,Matrix.mulVecLin_apply,
    Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.conjTranspose_apply,
    Complex.star_def,map_add,map_mul]
  ring

theorem undo_columns (h : SL2) (u : WeylPair) :
    (h:Mat2)ᵀ.mulVecLin ((↑(h⁻¹) : Mat2)ᵀ.mulVecLin u) = u := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,← Matrix.transpose_mul,
    ← SpecialLinearGroup.coe_mul,inv_mul_cancel,SpecialLinearGroup.coe_one,
    Matrix.transpose_one,Matrix.one_mulVec]

theorem redo_columns (h : SL2) (u : WeylPair) :
    (↑(h⁻¹) : Mat2)ᵀ.mulVecLin ((h:Mat2)ᵀ.mulVecLin u) = u := by
  simpa only [inv_inv] using undo_columns h⁻¹ u

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} [MeasurableSpace L] {B : SpinKinematics Z.action}
    {h : SL2} {g : L}

theorem position_match (matrix : B.matrix g = (↑(h⁻¹) : Mat2)ᵀ.mulVecLin) (w : Momentum) :
    spinTest h (coordinates (Z.action.position g w)) = coordinates w := by
  refine spinRay_extend (P := fun w => spinTest h (coordinates (Z.action.position g w)) =
    coordinates w) (by simp) ?_ ?_ ?_ w
  · intro x y hx hy
    simp only [map_add,hx,hy]
  · intro r x hx
    simp only [map_smul,hx]
  intro x
  rw [B.position_ray,matrix,ray_pull,undo_columns]

theorem fixed_offset {I : Finset UniformGradient.Chart} {e : ℝ} (p : Probe I)
    (he : 0 < e)
    (matrix : B.matrix g = (↑((Compose.spinBoost (rayAxis p.spinor) e)⁻¹) : Mat2)ᵀ.mulVecLin) :
    Z.action.position g p.w = p.w := by
  apply coordinates.injective
  apply (spinTest (Compose.spinBoost (rayAxis p.spinor) e)).injective
  rw [position_match matrix,axis_fixed p he]

#print axioms XuGap.EnergyUnits.pauli_ray
#print axioms XuGap.EnergyUnits.ray_pull
#print axioms XuGap.EnergyUnits.undo_columns
#print axioms XuGap.EnergyUnits.redo_columns
#print axioms XuGap.EnergyUnits.position_match
#print axioms XuGap.EnergyUnits.fixed_offset
end EnergyUnits
end XuGap
