import ActualPortPhysicalMixedLocalContactCoefficients432
import ActualPortEmuReflectedOriginalSigmaWord432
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

def actualPortPhysicalReflectedLocalRoster432(X:Sheen m B)(U:Skin m B)(i:Axis)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):List (Site (CSide m B)×ActualPortLocalPolyCoeff432):=
  w.map fun a=>(YM.CF.Fixed.partnerSite (CSide m B) i a.1,actualPortPhysicalReflectedMixedCoeffs432 X U i a.1 Z a.2)
def actualPortPhysicalDirectLocalRoster432 {N:Side}(V:TargetNativeGaugeField (N*2))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(v:List (Site N×ActualPortFieldLight432)):
    List (Site N×ActualPortLocalPolyCoeff432):=
  v.map fun a=>(a.1,actualPortPhysicalDirectMixedCoeffs432 V a.1 Z a.2)

theorem actualPortPhysicalReflectedRosterExact432(X:Sheen m B)(U:Skin m B)(i:Axis)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortOriginalToPhysicalSigma432 (CSide m B) (actualPortPhysicalReflectedSigmaWord432 X U i Z w)=
      ((actualPortPhysicalReflectedLocalRoster432 X U i Z w).map fun a=>actualPortGeneralPreSigmaLocal432 a.1 a.2).prod:=by
  unfold actualPortPhysicalReflectedSigmaWord432 actualPortPhysicalReflectedLocalRoster432
  induction w with
  | nil=>simp [actualPortOriginalToPhysicalSigma432]
  | cons a w ih=>
    simp only [List.map_cons,List.prod_cons,actualPortOriginalToPhysicalSigmaMul432,
      actualPortPhysicalReflectedMixedCoeffsExact432,ih]

theorem actualPortPhysicalDirectRosterExact432 {N:Side}[LinearOrder (AuxTx432 N)]
    (V:TargetNativeGaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (v:List (Site N×ActualPortFieldLight432)):
    actualPortPhysicalPreSigmaWord432 V Z v=((actualPortPhysicalDirectLocalRoster432 V Z v).map
      fun a=>actualPortGeneralPreSigmaLocal432 a.1 a.2).prod:=by
  unfold actualPortPhysicalPreSigmaWord432 actualPortPhysicalDirectLocalRoster432
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a ha
  exact actualPortPhysicalDirectMixedCoeffsExact432 (N:=N) V a.1 Z a.2

def actualPortPhysicalReflectedPairScalar432 {B m:Side}(o:Site (CSide m B))(R:ℝ)(d:Site (CSide m B))
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):ℂ:=
  (star (YM.CF.Reflect.chord (actualPortPhysicalWordParity432 w)) *
    (star ((w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod)*star (actualPortEmuReaderScale432 (B:=B) (m:=m) o R w))) *
    (((v.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod)*actualPortEmuReaderScale432 (B:=B) (m:=m) o R v)

def actualPortPhysicalReflectedPairRoster432(X:Sheen m B)(U:Skin m B)(i:Axis)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):List (Site (CSide m B)×ActualPortLocalPolyCoeff432):=
  (actualPortPhysicalReflectedLocalRoster432 X U i Z w ++ actualPortPhysicalDirectLocalRoster432 (actualPortNativeGaugeField432 U) Z v).map
    fun e=>(e.1,actualPortSeamLocalCoeffs432 d e.1 e.2)

theorem actualPortPhysicalRosterSeamWord432 {N:Side}[LinearOrder (AuxTx432 N)](d:Site N)
    (w:List (Site N×ActualPortLocalPolyCoeff432)):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      ((w.map fun e=>actualPortGeneralPreSigmaLocal432 e.1 e.2).prod)=
      ((w.map fun e=>actualPortGeneralPreSigmaLocal432 e.1 (actualPortSeamLocalCoeffs432 d e.1 e.2)).prod):=by
  induction w with
  | nil=>simp
  | cons a w ih=>simp only [List.map_cons,List.prod_cons,map_mul,actualPortSeamLocalCoeffsExact432,ih]

end
end Paper
#print axioms Paper.actualPortPhysicalReflectedRosterExact432
#print axioms Paper.actualPortPhysicalDirectRosterExact432
#print axioms Paper.actualPortPhysicalRosterSeamWord432
