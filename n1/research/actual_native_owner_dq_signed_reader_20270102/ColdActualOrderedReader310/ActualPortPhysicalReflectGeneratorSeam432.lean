import ActualPortPhysicalReflectGeneratorWhole432
import ActualPortNativeProperMirrorSiteCommute432
import ActualPortTargetMirrorSeam432
import ActualPortSeamBerezin432
/-! Actual old reflected physical generator after both the input and
output selected AP seam signs: at a site in strict past, or whose true
reflected partner is strict past, the exact opposite-cut coefficient
is -i times target IsMirror on the same generator. No independent
choice of a phase; the actual whole chord is handled separately. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset Complex
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 900000
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
theorem actualPortReflectSeamSignReal432 {N:Side}(d x:Site N):star (actualPortSeamSiteSign432 d x)=actualPortSeamSiteSign432 d x:=by
  unfold actualPortSeamSiteSign432
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro i hi
  unfold actualPortSeamSignOne432
  split <;> simp

theorem actualPortPhysicalReflectSeamBoth432 {N:Side}(x:Site N)
    (hx:N.val/2<(x 3).val∨N.val/2<((YM.CF.Fixed.partnerSite N 3 x) 3).val):
    let d:Site N:=fun _=>((N.val/2:ℕ):ZMod N.val)
    actualPortSeamSiteSign432 d x*actualPortSeamSiteSign432 d (YM.CF.Fixed.partnerSite N 3 x)=-1:=by
  intro d
  rcases hx with h|h
  · exact actualPortTargetMirrorSeamPast432 N x h
  · have hp:=actualPortTargetMirrorSeamPast432 N (YM.CF.Fixed.partnerSite N 3 x) h
    dsimp only at hp
    rw [YM.CF.Fixed.square_partnerSite N 3 x,mul_comm] at hp
    exact hp

theorem actualPortPhysicalReflectGeneratorSeam432
    (X:Sheen m B)(x:Site (CSide m B))(b:SpinIdx)(a:Fin 3)
    (hx:(CSide m B).val/2<(x 3).val∨(CSide m B).val/2<((YM.CF.Fixed.partnerSite (CSide m B) 3 x) 3).val)
    {θ:actualPortGrass432 (Tx (CSide m B) (Fin 3))→actualPortGrass432 (Tx (CSide m B) (Fin 3))}
    (h:actualPortTargetIsMirror432 θ):
    let N:=CSide m B
    let d:Site N:=fun _=>((N.val/2:ℕ):ZMod N.val)
    star (actualPortSeamSiteSign432 d x) •
      ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
        (actualPortOriginalToPhysicalSigma432 N (actualPortPhysicalReflectedSigmaGen432 X 3 x b a))=
      (-Complex.I) • θ (actualPortGrassGen432 (x,b,a)):=by
  intro N d
  rw [actualPortPhysicalReflectGeneratorWhole432 X x b a h,actualPortReflectSeamSignReal432,h.gluino,map_smul,map_sum]
  simp only [map_smul,actualPortSeamGenerator432,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [←actualPortTargetMirrorMatter432]
  have hs:actualPortSeamSiteSign432 d x*actualPortSeamSiteSign432 d (YM.CF.Fixed.partnerSite N 3 x)=-1:=
    actualPortPhysicalReflectSeamBoth432 x hx
  congr 1
  calc
    _=(actualPortSeamSiteSign432 d x*actualPortSeamSiteSign432 d (YM.CF.Fixed.partnerSite N 3 x))*
        (Complex.I*actualPortTargetMirrorSpin432 q b):=by ring
    _=_:=by rw [hs];ring
end
end Paper
#print axioms Paper.actualPortReflectSeamSignReal432
#print axioms Paper.actualPortPhysicalReflectSeamBoth432
#print axioms Paper.actualPortPhysicalReflectGeneratorSeam432
