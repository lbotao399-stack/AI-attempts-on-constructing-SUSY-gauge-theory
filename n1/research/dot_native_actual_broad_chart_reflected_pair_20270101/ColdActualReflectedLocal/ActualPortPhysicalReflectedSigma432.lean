import ActualPortOriginalNativeFourierReflect432
import ActualPortPhysicalCARGeneratorGauge432
import ActualPortPhysicalStrengthReflectedPath432
import ActualPortPhysicalCARLocalGauge432
/-! Explicit original Single sigma polynomial for the genuine theta
reflection of a physical PRE generator and local field. The anti-reader
coefficients are conjugated exactly once; the strength uses the signed
reflected path, not a forward square at the reflected site. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortOriginalAntiReader432(X:Sheen m B)(O:actualPortGrass432 (Single (CSide m B))):FC (Single (CSide m B)):=
  cc (actualPortNativeReaderAlg432 (Tset (CSide m B))ᶜ (postC X*cutM (Tset (CSide m B))ᶜ)
    (actualPortOriginalMarkedRightSupport432 X) O)

theorem actualPortOriginalAntiReaderSum432 {ι:Type*}[Fintype ι](X:Sheen m B)(H:ι→actualPortGrass432 (Single (CSide m B))):
    actualPortOriginalAntiReader432 X (∑i,H i)=∑i,actualPortOriginalAntiReader432 X (H i):=by
  simp only [actualPortOriginalAntiReader432,map_sum,actualPortCCSum432]
theorem actualPortOriginalAntiReaderMul432(X:Sheen m B)(U V:actualPortGrass432 (Single (CSide m B))):
    actualPortOriginalAntiReader432 X (U*V)=actualPortOriginalAntiReader432 X U * actualPortOriginalAntiReader432 X V:=by
  simp only [actualPortOriginalAntiReader432,map_mul,cc_mul]
theorem actualPortOriginalAntiReaderSmul432(X:Sheen m B)(z:ℂ)(O:actualPortGrass432 (Single (CSide m B))):
    actualPortOriginalAntiReader432 X (z•O)=star z•actualPortOriginalAntiReader432 X O:=by
  simp only [actualPortOriginalAntiReader432,map_smul,cc_smul]
theorem actualPortOriginalAntiReaderGen432(X:Sheen m B)(i:Single (CSide m B)):
    actualPortOriginalAntiReader432 X (actualPortGrassGen432 i)=
      actualPortNativeFourierOp432 (Tset (CSide m B))ᶜ (postC X*cutM (Tset (CSide m B))ᶜ) i:=by
  apply actualPortNativeReaderAlgAntiGen432
  rw [cc_mul,actualPortPostCReal432 (CSide m B) X,cut_real]

def actualPortPhysicalReflectedSigmaGen432(X:Sheen m B)(i:Axis)(x:Site (CSide m B))(b:SpinIdx)(a:Fin 3):
    actualPortGrass432 (Single (CSide m B)):=
  let N:=CSide m B
  let s:=(Tset N)ᶜ
  let J:=postC X*cutM s
  ∑c:Fin 3,∑q:Single N,
    star (actualPortAdjointLightMajoranaIntertwiner432 a c *
      actualPortNativeReflectFourierCoeff432 s J (YM.CF.Fixed.reflectP N i) ((x,b),(0,c)) q) • actualPortGrassGen432 q

theorem actualPortPhysicalReflectedSigmaGenEval432(X:Sheen m B)(i:Axis)(x:Site (CSide m B))(b:SpinIdx)(a:Fin 3):
    actualPortOriginalAntiReader432 X (actualPortPhysicalReflectedSigmaGen432 X i x b a)=
      theta (YM.CF.Fixed.reflectP (CSide m B) i) (actualPortPhysicalCARGen432 X x b a):=by
  rw [actualPortPhysicalCARGenFourierExpansion432,theta_sum]
  simp_rw [theta_smul,star_star,actualPortOriginalNativeFourierTheta432,Finset.smul_sum,smul_smul]
  unfold actualPortPhysicalReflectedSigmaGen432
  dsimp only
  simp only [actualPortOriginalAntiReaderSum432,actualPortOriginalAntiReaderSmul432,star_star,actualPortOriginalAntiReaderGen432]

def actualPortPhysicalReflectedSigmaLocal432(X:Sheen m B)(U:Skin m B)(i:Axis)(x:Site (CSide m B)):
    ActualPortFieldLight432→actualPortGrass432 (Single (CSide m B))
  | .strength rho sigma b=>
    ∑a:Fin 3,star (actualPortPhysicalSignedStrength432 U (YM.CF.Fixed.partnerSite (CSide m B) i x)
      ((square rho sigma).map (·.rotate (Signed.mirror i))) a) • actualPortPhysicalReflectedSigmaGen432 X i x b a
  | .bilinear upper=>
    ∑b:SpinIdx,∑c:SpinIdx,star (actualPortBilinearSpin432 upper b c) •
      (∑a:Fin 3,actualPortPhysicalReflectedSigmaGen432 X i x b a*actualPortPhysicalReflectedSigmaGen432 X i x c a)

theorem actualPortPhysicalReflectedSigmaLocalEval432(X:Sheen m B)(U:Skin m B)(i:Axis)(x:Site (CSide m B))(f:ActualPortFieldLight432):
    actualPortOriginalAntiReader432 X (actualPortPhysicalReflectedSigmaLocal432 X U i x f)=
      theta (YM.CF.Fixed.reflectP (CSide m B) i)
        (actualPortPhysicalPreCARLocal432 X (YM.CF.Fixed.reflConfig (CSide m B) i U) x f):=by
  cases f with
  | strength rho sigma b=>
    rw [actualPortPhysicalPreCARLocalStrength432,theta_sum]
    simp_rw [show ∀a:Fin 3,actualPortPhysicalCARGenCoeff432 X x b a=actualPortPhysicalCARGen432 X x b a from fun _=>rfl,
      theta_smul,star_star,actualPortPhysicalReflectedStrengthPath432]
    simp only [actualPortPhysicalReflectedSigmaLocal432,actualPortOriginalAntiReaderSum432,
      actualPortOriginalAntiReaderSmul432,star_star,actualPortPhysicalReflectedSigmaGenEval432]
  | bilinear upper=>
    rw [actualPortPhysicalPreCARLocalBilinear432,theta_sum]
    simp only [actualPortPhysicalReflectedSigmaLocal432,actualPortOriginalAntiReaderSum432]
    apply Finset.sum_congr rfl
    intro b hb
    rw [theta_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [actualPortOriginalAntiReaderSmul432,theta_smul,star_star,actualPortOriginalAntiReaderSum432,theta_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [actualPortOriginalAntiReaderMul432,theta_mul,actualPortPhysicalReflectedSigmaGenEval432,actualPortPhysicalReflectedSigmaGenEval432]
end
end Paper
#print axioms Paper.actualPortOriginalAntiReaderSum432
#print axioms Paper.actualPortOriginalAntiReaderMul432
#print axioms Paper.actualPortOriginalAntiReaderSmul432
#print axioms Paper.actualPortOriginalAntiReaderGen432
#print axioms Paper.actualPortPhysicalReflectedSigmaGenEval432
#print axioms Paper.actualPortPhysicalReflectedSigmaLocalEval432
