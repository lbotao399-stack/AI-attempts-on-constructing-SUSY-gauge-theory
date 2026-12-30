import ActualStrengthForce432
import YM.CF.Matter.Pair
noncomputable section
open Matrix Complex Paper
open scoped Matrix.Norms.L2Operator Matrix
namespace ActualFlowColorBridge432
open YM.CF
attribute [local instance] opCStarAlgebra

/-- Native symmetric-square triplet to literal author Pauli color.
The phase -i fixes the native symmetric invariant pairing to the identity. -/
def colorMap : Matrix (Fin 3) (Fin 3) ℂ :=
 !![I*SU.rt/2,0,-I*SU.rt/2; -SU.rt/2,0,-SU.rt/2; 0,-I,0]

theorem rt_square : SU.rt^2=2:=by simpa [pow_two] using SU.rt_sq
theorem conj_two : (starRingEnd ℂ) 2=2:=by simpa using (Complex.conj_ofReal (2:ℝ))
theorem rt_conj : (starRingEnd ℂ) SU.rt=SU.rt:=SU.rt_star
theorem colorMap_unitary : colorMap*star colorMap=1 := by
 ext i j; fin_cases i <;> fin_cases j <;>
  simp [colorMap,Matrix.mul_apply,Fin.sum_univ_three,Matrix.star_apply,rt_conj] <;>
  ring_nf <;> simp [Complex.I_sq,rt_square,conj_two]
theorem colorMap_pair : colorMap*SU.Pair.pairing*colorMapᵀ=1:=by
 ext i j; fin_cases i <;> fin_cases j <;>
  simp [colorMap,SU.Pair.pairing,Matrix.mul_apply,Fin.sum_univ_three] <;>
  ring_nf <;> norm_num [Complex.I_sq,rt_square]
theorem colorMap_det : colorMap.det=1:=by
 rw [Matrix.det_fin_three]
 simp [colorMap]
 ring_nf
 norm_num [Complex.I_sq,rt_square]

/-- Literal finite matrix intertwiner for every actual author SU2 entry. -/
theorem colorMap_intertwines (g:Paper.SU2):
 colorMap*SU.each g.val=Paper.adjoint g*colorMap:=by
 rw [show Paper.adjoint g = Matrix.of (fun a b=>(1/2:ℂ)*trace (Paper.pauli a*(g.val*Paper.pauli b*adjugate g.val))) by
    unfold Paper.adjoint; rw [ActualStrengthForce432.actual_SU2_adjugate_star]]
 simp_rw [adjugate_fin_two]
 ext i j; fin_cases i <;> fin_cases j <;>
  simp [colorMap,SU.each,Paper.pauli,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_two,trace_fin_two] <;>
  ring_nf <;> simp [Complex.I_sq,rt_square] <;> ring


#print axioms colorMap_unitary
#print axioms colorMap_pair
#print axioms colorMap_det
#print axioms colorMap_intertwines
end ActualFlowColorBridge432
