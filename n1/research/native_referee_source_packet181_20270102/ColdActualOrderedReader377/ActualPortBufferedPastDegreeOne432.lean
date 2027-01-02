import ActualPortBufferedFinePhysicalExtract432
/-! The actual physical sigma reindex and selected AP sign preserve
not just the past subalgebra but the degree-one linear past span.
This stronger property allows original whole-word reflection. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Reed YM.CF.Buffered Matrix Finset
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 850000
def actualPortBufferedPastDegreeOne432(N:Side)[LinearOrder (Tx N (Fin 3))]:
    Submodule ℂ (actualPortGrass432 (Tx N (Fin 3))) :=
  Submodule.span ℂ {O| ∃i:Tx N (Fin 3),(i.1 3).valMinAbs<0 ∧ O=actualPortGrassGen432 i}
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
local notation "N" => CSide m B
theorem actualPortBufferedPhysicalSigmaGenDegreeOne432 (d:Site N)(i:Single N)
    (hi:(i.1.1 3).valMinAbs<0):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (actualPortOriginalToPhysicalSigma432 N (actualPortGrassGen432 i))∈actualPortBufferedPastDegreeOne432 N:=by
  rw [actualPortOriginalSigmaInverseGen432,map_sum]
  apply Submodule.sum_mem
  intro p hp
  by_cases h:p.1=i.1.1
  · rcases p with ⟨x,c,a⟩
    have he:x=i.1.1:=h
    have hx:(x 3).valMinAbs<0:=by rw [he];exact hi
    rw [map_smul,actualPortSeamGenerator432]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨(x,c,a),hx,rfl⟩
  · rw [actualPortOriginalSigmaInverseCoeffLocal432 _ _ _ h,zero_smul,map_zero]
    exact Submodule.zero_mem _
theorem actualPortBufferedPhysicalDriftDegreeOne432(X:Sheen m B)(d:Site N)(i:Single N)
    (hi:(i.1.1 3).valMinAbs<0):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (actualPortOriginalToPhysicalSigma432 N
        (actualPortBufferedDriftSigma432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ) i))∈
        actualPortBufferedPastDegreeOne432 N:=by
  unfold actualPortBufferedDriftSigma432
  split
  · simp only [actualPortOriginalToPhysicalSigmaSum432,map_sum,actualPortOriginalToPhysicalSigmaSmul432,map_smul]
    apply Submodule.sum_mem
    intro q hq
    by_cases hs:q.1.1=i.1.1
    · exact Submodule.smul_mem _ _ (actualPortBufferedPhysicalSigmaGenDegreeOne432 d q (hs.symm ▸ hi))
    · rw [actualPortOriginalJLocal432 X i q (Ne.symm hs),zero_smul]
      exact Submodule.zero_mem _
  · exact actualPortBufferedPhysicalSigmaGenDegreeOne432 d i hi
end
end Paper
#print axioms Paper.actualPortBufferedPhysicalSigmaGenDegreeOne432
#print axioms Paper.actualPortBufferedPhysicalDriftDegreeOne432
