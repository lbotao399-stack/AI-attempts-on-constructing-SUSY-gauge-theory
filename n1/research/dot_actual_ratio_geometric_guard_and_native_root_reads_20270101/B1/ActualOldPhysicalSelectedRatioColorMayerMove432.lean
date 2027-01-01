import ActualOldPhysicalMayerColorBlockRegroup432

/-! Original ratio exponent has linear and TWO ordered
endpoint coordinate terms. On a complete 3-color physical
endpoint block, transform coefficient vector or matrix
together with the actual real coordinate O. Summing every
true color term gives invariant exponent; the individual
Mayer factors need not. Complete subset/support grouping
is still required in the original selected graph.
Source-only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open Matrix
open scoped Matrix BigOperators
noncomputable section
local notation "I"=>Fin 3

theorem actualOldPhysicalRatioLinearColorSum432
    (O:Matrix I I ℝ)(hO:O.transpose*O=1)(a z:I→ℝ):
    (∑i:I,(O*ᵥa) i*(O*ᵥz) i)=∑i:I,a i*z i:=by
  change dotProduct (O*ᵥa) (O*ᵥz)=dotProduct a z
  rw [←Matrix.dotProduct_mulVec,←Matrix.mulVec_mulVec,hO,Matrix.one_mulVec]

theorem actualOldPhysicalRatioOrderedPairColorSum432
    (O P:Matrix I I ℝ)(hO:O.transpose*O=1)(hP:P.transpose*P=1)
    (A:Matrix I I ℝ)(z w:I→ℝ):
    (∑i:I,∑j:I,(O*A*P.transpose) i j*(O*ᵥz) i*(P*ᵥw) j)=
      ∑i:I,∑j:I,A i j*z i*w j:=by
  have hEq:dotProduct (O*ᵥz) ((O*A*P.transpose)*ᵥ(P*ᵥw))=
      dotProduct z (A*ᵥw):=by
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_assoc P.transpose P,hP,Matrix.mul_one]
    rw [Matrix.mulVec_mulVec,←Matrix.dotProduct_mulVec,←Matrix.mulVec_mulVec,hO,Matrix.one_mulVec]
  simpa [dotProduct,mulVec,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] using hEq

/-- The actual linear endpoint block contributes one
complex coefficient (e.g. the original β prefactor) once. -/
theorem actualOldPhysicalRatioLinearMayerSumMove432
    (O:Matrix I I ℝ)(hO:O.transpose*O=1)(a z:I→ℝ)(κ:ℂ):
    actualOldNonemptyMayerSubset432 (Finset.univ:Finset I)
      (fun i=>Complex.exp (κ*((O*ᵥa) i*(O*ᵥz) i:ℝ))-1)=
    actualOldNonemptyMayerSubset432 (Finset.univ:Finset I)
      (fun i=>Complex.exp (κ*(a i*z i:ℝ))-1):=by
  apply actualOldMayerProperMovedBlock432
  simp only [←Finset.mul_sum]
  congr 1
  exact_mod_cast actualOldPhysicalRatioLinearColorSum432 O hO a z

theorem actualOldPhysicalRatioOrderedPairMayerSumMove432
    (O P:Matrix I I ℝ)(hO:O.transpose*O=1)(hP:P.transpose*P=1)
    (A:Matrix I I ℝ)(z w:I→ℝ)(κ:ℂ):
    actualOldNonemptyMayerSubset432 (Finset.univ:Finset (I×I))
      (fun ij=>Complex.exp (κ*((O*A*P.transpose) ij.1 ij.2*(O*ᵥz) ij.1*(P*ᵥw) ij.2:ℝ))-1)=
    actualOldNonemptyMayerSubset432 (Finset.univ:Finset (I×I))
      (fun ij=>Complex.exp (κ*(A ij.1 ij.2*z ij.1*w ij.2:ℝ))-1):=by
  apply actualOldMayerProperMovedBlock432
  simp only [←Finset.mul_sum,Fintype.sum_prod_type]
  congr 1
  exact_mod_cast actualOldPhysicalRatioOrderedPairColorSum432 O P hO hP A z w

/-- Anti-linear moves use conjugate κ; repeated endpoints
are allowed (O=P,z=w) without changing the original
ordered pair label or divisor. -/
theorem actualOldPhysicalRatioOrderedPairMayerSumAnti432
    (O P:Matrix I I ℝ)(hO:O.transpose*O=1)(hP:P.transpose*P=1)
    (A:Matrix I I ℝ)(z w:I→ℝ)(κ:ℂ):
    actualOldNonemptyMayerSubset432 (Finset.univ:Finset (I×I))
      (fun ij=>Complex.exp (star κ*((O*A*P.transpose) ij.1 ij.2*(O*ᵥz) ij.1*(P*ᵥw) ij.2:ℝ))-1)=
    star(actualOldNonemptyMayerSubset432 (Finset.univ:Finset (I×I))
      (fun ij=>Complex.exp (κ*(A ij.1 ij.2*z ij.1*w ij.2:ℝ))-1)):=by
  apply actualOldMayerAntiMovedBlock432
  simp only [map_sum,map_mul,Complex.conj_ofReal,←Finset.mul_sum,Fintype.sum_prod_type]
  congr 1
  exact_mod_cast actualOldPhysicalRatioOrderedPairColorSum432 O P hO hP A z w

end
end XuGap.ActualGeneratedComponentIntegrated851
