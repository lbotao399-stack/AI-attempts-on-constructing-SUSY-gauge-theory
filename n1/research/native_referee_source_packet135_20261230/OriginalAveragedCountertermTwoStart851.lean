import OriginalAveragedCountertermProducerAlgebra851
import Mathlib.Tactic.Abel

/-! Actual emitted two-start difference at shared levels, with the
same short reading map. No comparison of separately fitted readings. -/
namespace XuGap.OriginalAveragedColumnAlgebra851
open scoped BigOperators
noncomputable section
variable {𝕜:Type*}[Field 𝕜]
variable (Root:ℕ→Type*)(Child:∀s,Root s→Type*)(childAt:∀s (p:Root s),Child s p→Root (s+1))
  [∀s p,Fintype (Child s p)]
variable {V E:ℕ→Type*} [∀s,AddCommGroup (V s)][∀s,Module 𝕜 (V s)]
 [∀s,AddCommGroup (E s)][∀s,Module 𝕜 (E s)]
variable (Dp Dm:∀s,Root s→V s→ₗ[𝕜]E s)
 (P:∀s,Root s→E s→ₗ[𝕜]V s)
 (Jp Jm:∀s,Root s→V s≃ₗ[𝕜]V s)
 (Tp Tm:∀s (p:Root s),Child s p→E (s+1)→ₗ[𝕜]E s)
 (Np Nm:∀s,Root s→E s)
abbrev aqp:=actualBackwardQ Root Child childAt Dp P Jp Tp Np
abbrev aqm:=actualBackwardQ Root Child childAt Dm P Jm Tm Nm
abbrev aap:=actualBackwardA Root Child childAt Dp P Jp Tp Np
abbrev aam:=actualBackwardA Root Child childAt Dm P Jm Tm Nm
abbrev azp:=actualBackwardZ Root Child childAt Dp P Jp Tp Np
abbrev azm:=actualBackwardZ Root Child childAt Dm P Jm Tm Nm
def actualTwoStartForcing (s kp km:ℕ)(p:Root s):E s:=
    (∑u:Child s p,Tp s p u
      (aqp Root Child childAt Dp P Jp Tp Np (s+1) kp (childAt s p u)-
       aqm Root Child childAt Dm P Jm Tm Nm (s+1) km (childAt s p u)))+
    (∑u:Child s p,(Tp s p u-Tm s p u)
      (aqm Root Child childAt Dm P Jm Tm Nm (s+1) km (childAt s p u)))+
    (Np s p-Nm s p)
theorem actualTwoStartA (s kp km:ℕ)(p:Root s):
    aap Root Child childAt Dp P Jp Tp Np s kp p-
      aam Root Child childAt Dm P Jm Tm Nm s km p=
      actualTwoStartForcing Root Child childAt Dp Dm P Jp Jm Tp Tm Np Nm s kp km p:=by
  unfold aap aam actualBackwardA actualTwoStartForcing aqp aqm
  simp only [map_sub,LinearMap.sub_apply,Finset.sum_sub_distrib]
  abel
theorem actualTwoStartZ
    (s kp km:ℕ)(p:Root s):
    azp Root Child childAt Dp P Jp Tp Np s (kp+1) p-
      azm Root Child childAt Dm P Jm Tm Nm s (km+1) p=
      (Jp s p).symm
        (P s p (actualTwoStartForcing Root Child childAt Dp Dm P Jp Jm Tp Tm Np Nm s kp km p)-
          (Jp s p (azm Root Child childAt Dm P Jm Tm Nm s (km+1) p)-
           Jm s p (azm Root Child childAt Dm P Jm Tm Nm s (km+1) p))):=by
  rw [←actualTwoStartA]
  unfold azp azm
  rw [actualBackwardZ,actualBackwardZ]
  apply (Jp s p).injective
  simp only [map_sub,LinearEquiv.apply_symm_apply]
  abel
def actualReturnProjection (s:ℕ)(p:Root s)(x:E s):E s:=
  x-Dp s p ((Jp s p).symm (P s p x))
theorem actualTwoStartQ
    (hprojP:∀s p v,P s p (Dp s p v)=Jp s p v)
    (hprojM:∀s p v,P s p (Dm s p v)=Jm s p v)
    (s kp km:ℕ)(p:Root s):
    aqp Root Child childAt Dp P Jp Tp Np s (kp+1) p-
      aqm Root Child childAt Dm P Jm Tm Nm s (km+1) p=
      actualReturnProjection Root Dp P Jp s p
        (actualTwoStartForcing Root Child childAt Dp Dm P Jp Jm Tp Tm Np Nm s kp km p)-
      actualReturnProjection Root Dp P Jp s p
        ((Dp s p-Dm s p) (azm Root Child childAt Dm P Jm Tm Nm s (km+1) p)):=by
  unfold actualReturnProjection
  rw [←actualTwoStartA]
  unfold aqp aqm
  rw [actualBackwardQSplit,actualBackwardQSplit]
  unfold aap aam azm
  simp only [LinearMap.sub_apply,map_sub,hprojP,hprojM]
  simp only [actualBackwardZ,LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
  abel
theorem actualTwoStartShortReadings
    (hprojP:∀s p v,P s p (Dp s p v)=Jp s p v)
    (hprojM:∀s p v,P s p (Dm s p v)=Jm s p v)
    (s kp km:ℕ)(p:Root s):
    P s p (aqp Root Child childAt Dp P Jp Tp Np s kp p-
      aqm Root Child childAt Dm P Jm Tm Nm s km p)=0:=by
  unfold aqp aqm
  rw [map_sub,actualBackwardProjectionZero _ _ _ _ _ _ _ _ hprojP,
    actualBackwardProjectionZero _ _ _ _ _ _ _ _ hprojM,sub_self]
variable (L:ℕ→ℕ)(Mp Mm:∀s,Root s→V (s+1)≃ₗ[𝕜]V s)
  (parent:∀s,Root (s+1)→Root s)
abbrev avp:=actualForwardReading Root Child childAt L Dp P Jp Tp Np Mp parent
abbrev avm:=actualForwardReading Root Child childAt L Dm P Jm Tm Nm Mm parent
theorem actualTwoStartV
    (hparent:∀s p (u:Child s p),parent s (childAt s p u)=p)
    (r topP topM k:ℕ)(p:Root (r+k))(u:Child (r+k) p):
    avp Root Child childAt Dp P Jp Tp Np L Mp parent r topP (k+1) (childAt (r+k) p u)-
      avm Root Child childAt Dm P Jm Tm Nm L Mm parent r topM (k+1) (childAt (r+k) p u)=
      ((L (r+k)^4:ℕ):𝕜)⁻¹ • (Mp (r+k) p).symm
        ((avp Root Child childAt Dp P Jp Tp Np L Mp parent r topP k p-
          avm Root Child childAt Dm P Jm Tm Nm L Mm parent r topM k p)-
         (azp Root Child childAt Dp P Jp Tp Np (r+k) (topP-(r+k)) p-
          azm Root Child childAt Dm P Jm Tm Nm (r+k) (topM-(r+k)) p))-
      (Mp (r+k) p).symm
        (Mp (r+k) p (avm Root Child childAt Dm P Jm Tm Nm L Mm parent r topM (k+1) (childAt (r+k) p u))-
         Mm (r+k) p (avm Root Child childAt Dm P Jm Tm Nm L Mm parent r topM (k+1) (childAt (r+k) p u))):=by
  unfold avp avm azp azm
  simp_rw [actualForwardReadingChild Root Child childAt L Dp P Jp Tp Np Mp parent hparent,
    actualForwardReadingChild Root Child childAt L Dm P Jm Tm Nm Mm parent hparent]
  unfold childReading
  apply (Mp (r+k) p).injective
  simp only [map_sub,map_smul,LinearEquiv.apply_symm_apply,smul_sub]
  abel
end
end XuGap.OriginalAveragedColumnAlgebra851
#print axioms XuGap.OriginalAveragedColumnAlgebra851.actualTwoStartA
#print axioms XuGap.OriginalAveragedColumnAlgebra851.actualTwoStartZ
#print axioms XuGap.OriginalAveragedColumnAlgebra851.actualTwoStartQ
#print axioms XuGap.OriginalAveragedColumnAlgebra851.actualTwoStartShortReadings
#print axioms XuGap.OriginalAveragedColumnAlgebra851.actualTwoStartV
