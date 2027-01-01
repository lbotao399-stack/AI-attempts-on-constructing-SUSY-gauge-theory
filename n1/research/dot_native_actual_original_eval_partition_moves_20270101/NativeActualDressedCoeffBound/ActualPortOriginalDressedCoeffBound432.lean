import ActualPortOriginalBareSigmaBasis432
import ActualPortEmuStrengthSource432
/-! Uniform finite local coefficient bounds for the actual inverse spin
and matter dressing map. Bounds are independent of lattice period and
gauge field. They do not replace an eventual source-conditioned analytic
estimate for coefficients depending on U. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 800000
variable {m B:Side}

theorem actualPortOriginalPostCEntryNorm432(X:Sheen m B)(i j:Single (CSide m B)):
    ‖postC X i j‖≤1:=by
  exact (norm_entry (postC X) i j).trans_eq (CStarRing.norm_of_mem_unitary (LxxX X))

theorem actualPortOriginalJEntryNorm432(X:Sheen m B)(i j:Single (CSide m B)):
    ‖(postC X*cutM (Tset (CSide m B))ᶜ) i j‖≤1:=by
  rw [cutM,Matrix.mul_diagonal]
  split_ifs
  · simpa using actualPortOriginalPostCEntryNorm432 X i j
  · simp

theorem actualPortOriginalSigmaBasisCoeffNorm432(X:Sheen m B)(i j:Single (CSide m B)):
    ‖actualPortOriginalSigmaBasisCoeff432 X i j‖≤1:=by
  by_cases hj:j∈(Tset (CSide m B))ᶜ
  · simpa [actualPortOriginalSigmaBasisCoeff432,hj] using actualPortOriginalJEntryNorm432 X i j
  · by_cases h:i=j <;> simp [actualPortOriginalSigmaBasisCoeff432,hj,h]

theorem actualPortEmuInverseSourceColorNorm432(b:SpinIdx)(g:E)(i j:Slot):
    ‖actualPortEmuInverseSourceColor432 b g i j‖≤1:=by
  have hM:‖(matter g).val j i‖≤1:=
    (norm_entry (matter g).val j i).trans_eq (CStarRing.norm_of_mem_unitary (matter g).property)
  by_cases h:b∉plusHalf <;>
    simpa [actualPortEmuInverseSourceColor432,h,Matrix.star_apply,cc_apply,norm_star] using hM

theorem actualPortOriginalDressedCoeffNorm432(X:Sheen m B)(g:E)(y:Site (CSide m B))
    (c:SpinIdx)(d:Slot)(j:Single (CSide m B)):
    ‖∑ i:Slot,actualPortEmuInverseSourceColor432 c g d i*
      actualPortOriginalSigmaBasisCoeff432 X ((y,c),i) j‖≤3:=by
  calc
    _≤∑ i:Slot,‖actualPortEmuInverseSourceColor432 c g d i*
      actualPortOriginalSigmaBasisCoeff432 X ((y,c),i) j‖:=norm_sum_le _ _
    _≤∑ _i:Slot,(1:ℝ):=by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      simpa using mul_le_mul (actualPortEmuInverseSourceColorNorm432 c g d i)
        (actualPortOriginalSigmaBasisCoeffNorm432 X ((y,c),i) j)
        (norm_nonneg _) (by norm_num:0≤(1:ℝ))
    _=_:=by norm_num [Slot,Sheet]
end
end Paper
#print axioms Paper.actualPortOriginalPostCEntryNorm432
#print axioms Paper.actualPortOriginalJEntryNorm432
#print axioms Paper.actualPortOriginalSigmaBasisCoeffNorm432
#print axioms Paper.actualPortEmuInverseSourceColorNorm432
#print axioms Paper.actualPortOriginalDressedCoeffNorm432
