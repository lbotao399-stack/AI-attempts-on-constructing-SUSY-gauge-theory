import Step05ActualNativeCompletedGramPositive432

/-! Exact polarization of a finite sum of squared linear reads.
The receiver preserves all row labels; no matrix positivity is
imposed separately from the actual coefficient expression. -/
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Fintype J][DecidableEq I]

def rawTopFiniteQuadratic432(C:Matrix J I ℝ)(v:I→ℝ):ℝ:=
  (1/2)*∑j:J,(C*ᵥv) j ^ 2

theorem rawTopMatrixUnitRead432(C:Matrix J I ℝ)(i:I)(j:J):
    (C*ᵥ (Pi.single i 1)) j=C j i:=by
  simp [Matrix.mulVec,dotProduct,Pi.single_apply,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]

theorem rawTopFiniteQuadraticPolarization432(C:Matrix J I ℝ):
    (fun i k:I=>rawTopFiniteQuadratic432 C (Pi.single i 1+Pi.single k 1)-
      rawTopFiniteQuadratic432 C (Pi.single i 1)-rawTopFiniteQuadratic432 C (Pi.single k 1))=
        Cᵀ*C:=by
  funext i k
  unfold rawTopFiniteQuadratic432
  simp only [Matrix.mulVec_add,Pi.add_apply,rawTopMatrixUnitRead432,Matrix.mul_apply,Matrix.transpose_apply]
  have h:∑j:J,(C j i+C j k)^2=∑j:J,(C j i)^2+2*(∑j:J,C j i*C j k)+∑j:J,(C j k)^2:=by
    calc
      _=∑j:J,((C j i)^2+2*(C j i*C j k)+(C j k)^2):=by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=_:=by simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [h]
  ring

theorem rawTopFiniteQuadraticEnergy432(C:Matrix J I ℝ)(v:I→ℝ):
    v⬝ᵥ((Cᵀ*C)*ᵥv)=2*rawTopFiniteQuadratic432 C v:=by
  rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  unfold rawTopFiniteQuadratic432 dotProduct
  simp_rw [pow_two]
  ring

theorem rawTopFiniteQuadraticPolarPSD432(C:Matrix J I ℝ):
    (Cᵀ*C).PosSemidef:=by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self C

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopFiniteQuadraticPolarization432
#print axioms Step17Source.Occupied.Marked.rawTopFiniteQuadraticEnergy432
#print axioms Step17Source.Occupied.Marked.rawTopFiniteQuadraticPolarPSD432
