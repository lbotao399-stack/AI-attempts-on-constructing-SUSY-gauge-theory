import ActualOldProtectedRootedFrameGauge432

/-! Literal actual original protected full connector mean with
actual J-fold sample member and true length-L route. Every
sample retains ordered label and common original normalization. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathEdit948
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstProtectedConnectorMean432
    (Ubar:Config n)(rootL rootR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)
    (a:ActualFrameInput n)(zL zR:FrameVec I)(r0:I)
    (L J:ℕ)(axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I):Mat2:=
  (1/(L:ℂ)^(4*J)) •
    ∑ d:ActualFirstVariableOffsetChoice L J,
      actualFirstProtectedRootFrameMatrix432 Ubar rootL lift σL a zL r0 (member d)*
      actualFramePathMatrix Ubar a
        (endSigned rootL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl axis))*
      actualFirstProtectedRootFrameInverse432 Ubar rootR lift σR a zR r0 (member d)

theorem actualOldConnectorEndpointCommute432(x:Site n)(p q:List Step):
    endSigned (endSigned x p) q=endSigned (endSigned x q) p:=by
  rw [←endSigned_append,←endSigned_append]
  apply actualSameLiftEnd
  intro j
  simp [List.count_append]
  omega

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {L J:ℕ}

theorem actualOldProtectedConnectorMemberEnds432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(d:ActualFirstVariableOffsetChoice L J):
    endSigned D.rootL (actualOrderedLiftRoute D.σL (D.lift (D.member d)))=
      endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d))∧
    endSigned (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d))) (List.replicate L (.inl D.axis))=
      endSigned D.rootR (actualOrderedLiftRoute D.σR (D.lift (D.member d))):=by
  constructor
  · rw [actualOrderedRouteEndpoint,D.memberLift]
  · rw [actualOldConnectorEndpointCommute432,D.rootSpacing,actualOrderedRouteEndpoint,D.memberLift]

theorem actualOldProtectedConnectorMeanGauge432(g:Site N.val→SU2)(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(a:ActualFrameInput N.val)(zL zR:FrameVec I):
    actualFirstProtectedConnectorMean432 (actualOldJetGaugeField432 g U) D.rootL D.rootR D.lift D.σL D.σR
      (actualOldFrameInputGauge432 g a) (actualOldFrameLogGauge432 (g D.rootL) zL)
      (actualOldFrameLogGauge432 (g D.rootR) zR) D.r0 L J D.axis D.member=
      fundamental (g D.rootL)*actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR
      a zL zR D.r0 L J D.axis D.member*fundamental ((g D.rootR)⁻¹):=by
  unfold actualFirstProtectedConnectorMean432
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [actualOldProtectedRootFrameGauge432,actualOldFramePathMatrixGauge432,
    actualOldProtectedRootFrameInverseGauge432]
  have h:=actualOldProtectedConnectorMemberEnds432 N D d
  rw [h.1,h.2]
  let F:=fundamental (g D.rootL)
  let R:=fundamental (g D.rootR)⁻¹
  let A:=actualFirstProtectedRootFrameMatrix432 U D.rootL D.lift D.σL a zL D.r0 (D.member d)
  let B:=actualFramePathMatrix U a (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d))) (List.replicate L (.inl D.axis))
  let C:=actualFirstProtectedRootFrameInverse432 U D.rootR D.lift D.σR a zR D.r0 (D.member d)
  let x:=g (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d)))
  let y:=g (endSigned D.rootR (actualOrderedLiftRoute D.σR (D.lift (D.member d))))
  change (F*A*fundamental x⁻¹)*(fundamental x*B*fundamental y⁻¹)*(fundamental y*C*R)=F*(A*B*C)*R
  rw [show (F*A*fundamental x⁻¹)*(fundamental x*B*fundamental y⁻¹)*(fundamental y*C*R)=
    F*A*(fundamental x⁻¹*fundamental x)*B*(fundamental y⁻¹*fundamental y)*C*R by noncomm_ring,
    actualOldFundProductInv432,actualOldFundProductInv432,mul_one,mul_one]
  noncomm_ring

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldProtectedConnectorMeanGauge432
