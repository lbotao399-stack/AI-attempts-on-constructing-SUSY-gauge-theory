import ActualPortSeamGaussian432
import ActualPortPhysicalReflectGeneratorSeam432
import ActualPortBufferedFinePhysicalExtract432
import ActualPortOriginalPhysicalSigmaInverse432
import ActualPortOriginalPhysicalSigmaLeftInverse432
import ActualPortSeamBerezin432
/-! Same actual terminal native anti-reader, physical Majorana
inverse and selected AP sign. The canonical physical extractor
and reader are exact on every original Fine mark, not an
independent polynomial representation or arbitrary phase. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Phase YM.CF.Spire YM.CF.Reed YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 850000
theorem actualPortBufferedSeamStar432(N:Side)(d:Site N):
    star (actualPortSeamUnitary432 N (Fin 3) d).val=(actualPortSeamUnitary432 N (Fin 3) d).val:=actualPortSeamUnitaryStar432 d
theorem actualPortBufferedSeamExteriorInvol432(N:Side)[LinearOrder (Tx N (Fin 3))]
    (d:Site N)(O:actualPortGrass432 (Tx N (Fin 3))):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin' O)=O:=by
  let V:=actualPortSeamUnitary432 N (Fin 3) d
  have ht:V.valᵀ=V.val:=actualPortSeamUnitaryTranspose432 d
  have hS:star V.val=V.val:=actualPortBufferedSeamStar432 N d
  have h:V.val*V.val=1:=by nth_rw 2 [←hS];exact V.property.2
  change ((ExteriorAlgebra.map (V.valᵀ).toLin').comp (ExteriorAlgebra.map (V.valᵀ).toLin')) O=O
  rw [ExteriorAlgebra.map_comp_map,←Matrix.toLin'_mul,ht,h,Matrix.toLin'_one,ExteriorAlgebra.map_id]
  rfl
variable {m B:Side}
local notation "N"=>CSide m B
variable [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
def actualPortBufferedPhysicalAntiReader432(X:Sheen m B)(d:Site N)(O:actualPortGrass432 (Tx N (Fin 3))):FC (Single N):=
  actualPortOriginalAntiReader432 X (actualPortPhysicalToOriginalSigma432 N
    (ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin' O))
theorem actualPortBufferedPhysicalReaderReentry432(X:Sheen m B)(d:Site N)(A:FC (Single N))
    {S:Finset (Single N)}{b:Bool}(hA:Fine (Tset N) S b A):
    actualPortBufferedPhysicalAntiReader432 X d (actualPortBufferedPhysicalFineSigma432 X d A)=A:=by
  unfold actualPortBufferedPhysicalAntiReader432 actualPortBufferedPhysicalFineSigma432
  rw [actualPortBufferedSeamExteriorInvol432,actualPortOriginalPhysicalSigmaInverse432]
  exact actualPortBufferedOriginalFineSigmaRead432 X A hA
theorem actualPortBufferedPhysicalReaderMul432(X:Sheen m B)(d:Site N)
    (O Q:actualPortGrass432 (Tx N (Fin 3))):
    actualPortBufferedPhysicalAntiReader432 X d (O*Q)=
      actualPortBufferedPhysicalAntiReader432 X d O*actualPortBufferedPhysicalAntiReader432 X d Q:=by
  unfold actualPortBufferedPhysicalAntiReader432 actualPortPhysicalToOriginalSigma432
  simp only [map_mul,actualPortOriginalAntiReaderMul432]
theorem actualPortBufferedPhysicalReaderSmul432(X:Sheen m B)(d:Site N)(z:ℂ)
    (O:actualPortGrass432 (Tx N (Fin 3))):
    actualPortBufferedPhysicalAntiReader432 X d (z • O)=star z • actualPortBufferedPhysicalAntiReader432 X d O:=by
  unfold actualPortBufferedPhysicalAntiReader432 actualPortPhysicalToOriginalSigma432
  simp only [map_smul,actualPortOriginalAntiReaderSmul432]
end
end Paper
#print axioms Paper.actualPortBufferedSeamExteriorInvol432
#print axioms Paper.actualPortBufferedPhysicalReaderReentry432
#print axioms Paper.actualPortBufferedPhysicalReaderMul432
#print axioms Paper.actualPortBufferedPhysicalReaderSmul432
