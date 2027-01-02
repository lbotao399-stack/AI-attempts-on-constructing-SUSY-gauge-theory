import ActualPortBufferedPhysicalReaderReentry432
import ActualBufferedOppositePlanePhase432
import ActualPortPhysicalReflectGeneratorSeam432
import ActualPortPhysicalPreCARFine432
/-! Actual opposite-plane AP lift corrects the odd source mismatch.
The physical inverse reader remains the same selected-cut map. -/
namespace Paper
open YM YM.CF YM.CF.Buffered YM.CF.Scroll YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Phase YM.CF.Spire YM.CF.Reed YM.CF.Rush YM.Lattice Matrix Finset Complex
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {m B:Side}
local notation "N" => CSide m B
variable [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
theorem actualPortBufferedSelectedGenRead432 (X:Sheen m B)(d:Site N)(x:Site N)(b:SpinIdx)(a:Fin 3):
    actualPortBufferedPhysicalAntiReader432 X d (actualPortGrassGen432 (x,b,a))=
      star (actualPortSeamSiteSign432 d x) • actualPortPhysicalCARGen432 X x b a:=by
  unfold actualPortBufferedPhysicalAntiReader432
  rw [actualPortSeamGenerator432,actualPortPhysicalSigmaSmul432,actualPortOriginalAntiReaderSmul432]
  rfl
theorem actualPortBufferedOppositeGen432 (X:Sheen m B)(x:Site N)(b:SpinIdx)(a:Fin 3)
    (hx:(N).val/2<(x 3).val∨(N).val/2<((YM.CF.Fixed.partnerSite N 3 x) 3).val)
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ):
    let d:Site N:=fun _=>(((N).val/2:ℕ):ZMod (N).val)
    theta (prepU (plane 3 ((N).val:ℤ)) (YM.CF.Fixed.pinSpin 3) inert N)
      (actualPortBufferedPhysicalAntiReader432 X d (actualPortGrassGen432 (x,b,a)))=
      (-Complex.I) • actualPortBufferedPhysicalAntiReader432 X d (θ (actualPortGrassGen432 (x,b,a))) :=by
  intro d
  have hg:=actualPortPhysicalReflectGeneratorSeam432 X x b a hx h
  dsimp only at hg
  change star (actualPortSeamSiteSign432 d x) •
      ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
        (actualPortOriginalToPhysicalSigma432 N (actualPortPhysicalReflectedSigmaGen432 X 3 x b a))=
      (-Complex.I) • θ (actualPortGrassGen432 (x,b,a)) at hg
  have hr:=congrArg (actualPortBufferedPhysicalAntiReader432 X d) hg
  rw [actualPortBufferedPhysicalReaderSmul432,actualPortBufferedPhysicalReaderSmul432,star_star] at hr
  have hr0:actualPortBufferedPhysicalAntiReader432 X d
      (ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (actualPortOriginalToPhysicalSigma432 N (actualPortPhysicalReflectedSigmaGen432 X 3 x b a)))=
      theta (YM.CF.Fixed.reflectP N 3) (actualPortPhysicalCARGen432 X x b a):=by
    unfold actualPortBufferedPhysicalAntiReader432
    rw [actualPortBufferedSeamExteriorInvol432,actualPortOriginalPhysicalSigmaInverse432,actualPortPhysicalReflectedSigmaGenEval432]
  rw [hr0,star_neg,show star (Complex.I:ℂ)= -Complex.I from Complex.conj_I,neg_neg] at hr
  have hf:Fine (Tset N) Finset.univ true
      (actualPortBufferedPhysicalAntiReader432 X d (actualPortGrassGen432 (x,b,a))) :=by
    rw [actualPortBufferedSelectedGenRead432]
    exact (actualPortPhysicalCARGenFine432 X x b a Finset.univ (by simp)).scale _
  have hP0:plane 3 0=YM.CF.Fixed.reflShape 3:=by simp [plane,YM.CF.Fixed.reflShape]
  have hu:=actualBufferedOppositePlaneAP432 N 3 (YM.CF.Fixed.pinSpin 3)
  rw [hP0] at hu
  have hp:=actualBufferedThetaParitySign432
    (prepU (plane 3 ((N).val:ℤ)) (YM.CF.Fixed.pinSpin 3) inert N)
    (YM.CF.Fixed.reflectP N 3) hu hf
  rw [hp,actualPortBufferedSelectedGenRead432,theta_smul,star_star,if_pos rfl,hr,smul_smul]
  congr 1
  ring
end
end Paper
#print axioms Paper.actualPortBufferedSelectedGenRead432
#print axioms Paper.actualPortBufferedOppositeGen432
