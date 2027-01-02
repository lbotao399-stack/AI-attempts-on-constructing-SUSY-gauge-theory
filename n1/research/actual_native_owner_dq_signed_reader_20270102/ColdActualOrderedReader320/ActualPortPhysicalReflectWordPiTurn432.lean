import ActualPortPhysicalReflectedCoeffMap432
import ActualPortPhysicalReflectGeneratorSeam432
import ActualPortNativePiTurnOldMirrorCancel432
/-! The ACTUAL old reflected physical generator word (all source
occurrences and their input/output selected seam signs), whole
degree chord, and original-to-real sigma map, after the one actual
proper pi-turn, equal target IsMirror of the turned word. No
independent phase or arbitrary old/target label identification. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset Complex
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
theorem actualPortPhysicalReflectWordPiTurn432(X:Sheen m B)
    (w:List (Tx (CSide m B) (Fin 3)))
    (hw:∀i∈w,(CSide m B).val/2<(i.1 3).val∨
      (CSide m B).val/2<((YM.CF.Fixed.partnerSite (CSide m B) 3 i.1) 3).val)
    {θ:actualPortGrass432 (Tx (CSide m B) (Fin 3))→actualPortGrass432 (Tx (CSide m B) (Fin 3))}
    (h:actualPortTargetIsMirror432 θ):
    let N:=CSide m B
    let d:Site N:=fun _=>((N.val/2:ℕ):ZMod N.val)
    actualPortNativePiTurnGrass432 d
      (actualPortReflectDegreeChord432 w.length •
        ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
          (actualPortOriginalToPhysicalSigma432 N
            ((w.map fun i=>star (actualPortSeamSiteSign432 d i.1) •
              actualPortPhysicalReflectedSigmaGen432 X 3 i.1 i.2.1 i.2.2).prod)))=
      θ (actualPortNativePiTurnGrass432 d ((w.map actualPortGrassGen432).prod)):=by
  intro N d
  have hr:ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
          (actualPortOriginalToPhysicalSigma432 N
            ((w.map fun i=>star (actualPortSeamSiteSign432 d i.1) •
              actualPortPhysicalReflectedSigmaGen432 X 3 i.1 i.2.1 i.2.2).prod))=
      (w.map fun i=>(-Complex.I) • θ (actualPortGrassGen432 i)).prod:=by
    induction w with
    | nil=>simp [actualPortOriginalToPhysicalSigma432]
    | cons i w ih=>
      have hi:=hw i (by simp)
      rcases i with ⟨x,b,a⟩
      simp only [List.map_cons,List.prod_cons,actualPortOriginalToPhysicalSigmaMul432,
        actualPortOriginalToPhysicalSigmaSmul432,map_mul,map_smul]
      rw [actualPortPhysicalReflectGeneratorSeam432 X x b a hi h,ih (fun i hi=>hw i (by simp [hi]))]
  rw [hr,actualPortNativePiTurnOldMirrorCancel432 h]
end
end Paper
#print axioms Paper.actualPortPhysicalReflectWordPiTurn432
