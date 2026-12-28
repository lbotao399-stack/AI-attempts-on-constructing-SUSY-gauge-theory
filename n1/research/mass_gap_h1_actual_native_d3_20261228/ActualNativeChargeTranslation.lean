import XuGap.ActualNativeSuperalgebra
import XuGap.ActualNativeGrade
import XuGap.ActualOriginalFieldShift
noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U:Ultrafilter ℕ) (S:JointSpectrum H) (e:ℕ→ℝ) (hp:∀ n,0<e n)
theorem actualDiagonal_translation (A:ActualDiagonalOp S e) (z:FourMomentum)
    (h:∀ i (x:S.resolution.smooth),
      (A.F i ⟨S.U ((e i)⁻¹ • z) x,S.U_smooth _ x.property⟩:H)=
        S.U ((e i)⁻¹ • z) (A.F i x:H))
    (x:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth):
    (A.native hp U (nativeTranslatedCore U S e (fun n=>(hp n).le) hp z x):Hilbert U S e (fun n=>(hp n).le))=
      (actualJointSpectrum U S e (fun n=>(hp n).le) hp).U z (A.native hp U x):=by
  let B:=actualDiagonalRow S e hp A.F A.degree A.raw
  exact actualOriginalField_shift U S e (fun n=>(hp n).le) hp z A.F A.F h
    B.bounds.1 B.bounds.2 B.bounds.1 B.bounds.2 A.degree A.degree B.rows B.rows x

variable {ι L:Type*} [CompleteSpace H] [Group L] [TopologicalSpace L]
  (X:ContinuumSector S L ι)
theorem actualNativeQ_translation (b:Bool) (i:Fin 2) (z:Momentum)
    (x:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth):
    ((actualQOp X e hp b i).native hp U ((actualJointSpectrum U S e (fun n=>(hp n).le) hp).translate z x):Hilbert U S e (fun n=>(hp n).le))=
    (actualJointSpectrum U S e (fun n=>(hp n).le) hp).U (splitPosition z) ((actualQOp X e hp b i).native hp U x):=by
  exact actualDiagonal_translation U S e hp (actualQOp X e hp b i) (splitPosition z)
    (fun n v=>by
      have hs:splitPosition ((e n)⁻¹ • z)=(e n)⁻¹ • splitPosition z:=rfl
      simp only [actualQOp,actualOriginalQ,LinearMap.smul_apply,Submodule.coe_smul,map_smul]
      congr 1
      cases b
      · simp only [Bool.false_eq_true,if_false]
        simpa only [JointSpectrum.translate,hs] using congrArg Subtype.val (X.charge i ((e n)⁻¹ • z) v)
      · simp only [if_true]
        simpa only [JointSpectrum.translate,hs] using congrArg Subtype.val (X.chargeAdj i ((e n)⁻¹ • z) v)) x

theorem actualNativeGrade_translation (z:FourMomentum)
    (x:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth):
    (actualNativeGrading X e hp U).sign ((actualJointSpectrum U S e (fun n=>(hp n).le) hp).U z x)=
      (actualJointSpectrum U S e (fun n=>(hp n).le) hp).U z ((actualNativeGrading X e hp U).sign x):=by
  let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
  let y:=nativeTranslatedCore U S e (fun n=>(hp n).le) hp z x
  change (actualNativeGrading X e hp U).sign y=T.U z ((actualNativeGrading X e hp U).sign x)
  have hh:=actualDiagonal_translation U S e hp (actualGradeOp X e hp) z
    (fun n v=> DFunLike.congr_fun (X.grading ((e n)⁻¹ • z)).eq (v:H)) x
  change ((actualGradeOp X e hp).rapid hp U).value _ y=T.U z (((actualGradeOp X e hp).rapid hp U).value _ x) at hh
  rw [actualNativeGrade_agreement X e hp U y,actualNativeGrade_agreement X e hp U x] at hh
  exact hh

theorem actualNativeGrade_translation_global (z:FourMomentum):
    Commute (actualNativeGrading X e hp U).sign
      ((actualJointSpectrum U S e (fun n=>(hp n).le) hp).U z):=by
  change actualNativeGradeSign X e hp U*(actualJointSpectrum U S e (fun n=>(hp n).le) hp).U z=
    (actualJointSpectrum U S e (fun n=>(hp n).le) hp).U z*actualNativeGradeSign X e hp U
  rw [actualJointSpectrum_translation]
  apply hilbert_ext_embed
  intro u
  unfold actualNativeGradeSign NativeBoundedMap.limit scaledTranslation
  simp only [ContinuousLinearMap.mul_apply,mapHilbert_embed]
  congr 1
  apply (equiv U S e (fun n=>(hp n).le)).injective
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun (X.grading ((e i)⁻¹ • z)).eq (u.seq.val i)
#print axioms XuGap.ActualUltraPreHilbert.actualNativeGrade_translation_global

#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_translation
#print axioms XuGap.ActualUltraPreHilbert.actualNativeQ_translation
#print axioms XuGap.ActualUltraPreHilbert.actualNativeGrade_translation
end ActualUltraPreHilbert
end XuGap
