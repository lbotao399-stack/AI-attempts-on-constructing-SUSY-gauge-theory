import ActualPortPhysicalReflectedPairRosterCore432
import ActualPortOriginalReflectedPhysicalPairCutFiber432
/-! The actual physical reflected pair polynomial, transported to the
literal target AP cut, is exactly a single whole local coefficient-word
on the reflected and direct physical sites. Seam, parity and scale are
the explicit external scalar; each local coefficient is the actual
signed-path source and actual native theta spin/color transform.
No factorization of the expectation or forward plaquette identification. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortPhysicalReflectedPairRosterExact432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(R:ℝ)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 (CSide m B) (Fin 3) d).valᵀ).toLin'
      (actualPortOriginalReflectedPhysicalPairPolynomial432 X o U R i d Z w v)=
      actualPortPhysicalReflectedPairScalar432 (B:=B) (m:=m) o R d w v •
      ((actualPortPhysicalReflectedPairRoster432 X U i d Z w v).map fun e=>actualPortGeneralPreSigmaLocal432 e.1 e.2).prod:=by
  unfold actualPortOriginalReflectedPhysicalPairPolynomial432 actualPortEmuReflectedOriginalSigmaWord432 actualPortEmuDirectOriginalSigmaWord432
  rw [actualPortOriginalToPhysicalSigmaMul432,actualPortOriginalToPhysicalSigmaSmul432,
    actualPortOriginalToPhysicalSigmaSmul432,actualPortPhysicalOriginalSigmaLeftInverse432,
    actualPortPhysicalReflectedRosterExact432,actualPortPhysicalDirectRosterExact432,
    smul_mul_smul_comm,map_smul,←List.prod_append,←List.map_append,actualPortPhysicalRosterSeamWord432]
  unfold actualPortPhysicalReflectedPairScalar432 actualPortPhysicalReflectedPairRoster432
  rw [List.map_map]
  rfl

end
end Paper
#print axioms Paper.actualPortPhysicalReflectedPairRosterExact432
