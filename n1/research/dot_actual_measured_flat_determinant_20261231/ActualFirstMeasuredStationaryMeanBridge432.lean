import ActualFirstNormalizedLieMeanDerivative432
import ActualFirstMeasuredFlatDQRootGradient432
import ActualFirstStationaryConnectorTangent432
import ActualFrameFlatProjectedY432
import ActualFirstRecordStationaryK1Rooted432

/-! Actual per-record normalized measured derivative is the same
actual unnormalized stationary K1 read. Only the exact flat frame
velocity equality H/G and the per-record K1/rootedBond leaf are
used; all functions and sample rosters below are literal. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
variable (N:ℕ+){I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {L J:ℕ}

def actualFirstRecordStationaryRoster432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J):
    ActualOrdinaryBondStationaryRoster N.val L J I I where
  axis:=D.axis
  leftRoot:=D.r0
  rightRoot:=D.r0
  left:=D.member
  right:=D.member

def actualFirstFlatJointUnnormalized432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (p:ActualFrameInput N.val×FrameVec I×FrameVec I):Mat2:=
  actualFirstProtectedConnectorMean432 (fun _=>1)
    D.rootL D.rootR D.lift D.σL D.σR p.1 p.2.1 p.2.2 D.r0 L J D.axis D.member

def actualFirstStationaryJointCurve432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:ActualFrameInput N.val)(t:ℝ):ActualFrameInput N.val×FrameVec I×FrameVec I:=
  (t • A,
    actualOrdinaryFrameGerm (actualOrderedFrameTable D.rootL D.lift D.σL) A t,
    actualOrdinaryFrameGerm (actualOrderedFrameTable D.rootR D.lift D.σR) A t)

def actualFirstStationaryJointVelocity432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:ActualFrameInput N.val):ActualFrameInput N.val×FrameVec I×FrameVec I:=
  (A,actualOrdinaryFrameLinearJet (actualOrderedFrameTable D.rootL D.lift D.σL) A,
     actualOrdinaryFrameLinearJet (actualOrderedFrameTable D.rootR D.lift D.σR) A)

theorem actualFirstStationaryJointCurveDerivative432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:ActualFrameInput N.val):
    HasDerivAt (actualFirstStationaryJointCurve432 N D A)
      (actualFirstStationaryJointVelocity432 N D A) 0:=by
  have h (W:ActualFramePairRoutes N.val I FrameOrder):
      HasDerivAt (actualOrdinaryFrameGerm W A) (actualOrdinaryFrameLinearJet W A) 0:=by
    unfold actualOrdinaryFrameGerm
    have h1:HasDerivAt (fun t:ℝ=>t • actualOrdinaryFrameLinearJet W A)
        (actualOrdinaryFrameLinearJet W A) 0:=by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const (actualOrdinaryFrameLinearJet W A)
    have h2:HasDerivAt (fun t:ℝ=>t^2 • actualOrdinaryFrameQuadraticJet W A)
        (0:FrameVec I) 0:=by
      simpa using ((hasDerivAt_id (0:ℝ)).pow 2).smul_const (actualOrdinaryFrameQuadraticJet W A)
    simpa using h1.add h2
  have hb:HasDerivAt (fun t:ℝ=>t • A) A 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const A
  exact hb.prodMk ((h _).prodMk (h _))

/-- Actual stationary unnormalized sample mean equals the same
literal protected joint connector on this stationary joint curve.
The actual member lift identifies the start of the straight path;
the exact rooted-frame definitions are unchanged. -/
theorem actualFirstStationaryJointMeanExact432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:ActualFrameInput N.val)(t:ℝ):
    actualFirstFlatJointUnnormalized432 N D (actualFirstStationaryJointCurve432 N D A t)=
      actualOrdinaryBondAverageGerm L J
        (actualOrderedFrameTable D.rootL D.lift D.σL)
        (actualOrderedFrameTable D.rootR D.lift D.σR)
        (actualFirstRecordStationaryRoster432 N D) A t:=by
  unfold actualFirstFlatJointUnnormalized432 actualFirstStationaryJointCurve432
    actualFirstProtectedConnectorMean432 actualOrdinaryBondAverageGerm
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  simp [actualOrdinaryBondConnectorGerm,actualOrdinaryRootedFrameGerm,
    actualOrdinaryRootedFrameInverseGerm,actualFirstRecordStationaryRoster432,
    actualFirstProtectedRootFrameMatrix432,actualFirstProtectedRootFrameInverse432,
    actualOrderedFrameTable,D.memberLift]

/-- Exact stationary frame linear velocity equals the actual
measured H/G velocity on the same finite pair table. This is
the one H/G identity furnished by the actual mixed-pair source. -/
def ActualFirstFlatMeasuredFrameVelocityReceipt432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J):Prop:=
  ∀ A:ActualFrameInput N.val,
    actualFirstProtectedJointVelocity432 N (fun _=>1) D A=
      actualFirstStationaryJointVelocity432 N D A

/-- Actual stationary unnormalized averaged Lie derivative equals
the measured full normalized derivative on the SAME rebuilt flat
record. t² stationary z corrections vanish only at first derivative. -/
theorem actualFirstMeasuredStationaryMeanDerivative432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hL:0<L)(hzL:D.zL=0)(hzR:D.zR=0)
    (hV:ActualFirstFlatMeasuredFrameVelocityReceipt432 N D)
    (A:ActualFrameInput N.val)(c:Fin 3):
    colorCoeff (fderiv ℝ (actualFirstProtectedJointMean432 N (fun _=>1) D)
      (0,D.zL,D.zR) (actualFirstProtectedJointVelocity432 N (fun _=>1) D A)) c=
      actualOrdinaryPredictorK1 L J
        (actualOrderedFrameTable D.rootL D.lift D.σL)
        (actualOrderedFrameTable D.rootR D.lift D.σR)
        (actualFirstRecordStationaryRoster432 N D) A c:=by
  let p:=actualFirstStationaryJointCurve432 N D A
  let v:=actualFirstStationaryJointVelocity432 N D A
  let M:=fun t=>actualFirstFlatJointUnnormalized432 N D (p t)
  have hp:HasDerivAt p v 0:=actualFirstStationaryJointCurveDerivative432 N D A
  have hp0:p 0=(0,D.zL,D.zR):=by
    simp [p,actualFirstStationaryJointCurve432,actualOrdinaryFrameGerm,hzL,hzR]
  have hM0:M 0=1:=by
    unfold M
    rw [hp0]
    unfold actualFirstFlatJointUnnormalized432
    rw [hzL,hzR]
    exact actualFirstFlatProtectedConnectorMean432 D.rootL D.rootR D.lift D.σL D.σR
      D.r0 L J hL D.axis D.member
  have hf:ContDiff ℝ ⊤ (actualFirstFlatJointUnnormalized432 N D):=
    actualFirstProtectedConnectorMeanSmooth432 (fun _=>1)
      D.rootL D.rootR D.lift D.σL D.σR D.r0 L J D.axis D.member
  have hdM:HasDerivAt M (fderiv ℝ (actualFirstFlatJointUnnormalized432 N D)
      (0,D.zL,D.zR) v) 0:=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq hp hp0.symm
  have hNorm:=actualFirstNormalizedLieMeanDerivative432 M _ hdM hM0 c
  have hUnnorm:=actualFirstColorCoeffHasDerivAt432 M _ hdM c
  have hMeanDiff:DifferentiableAt ℝ
      (actualFirstProtectedJointMean432 N (fun _=>1) D) (0,D.zL,D.zR):=by
    -- Direct actual normalization on the true nonzero flat mean.
    unfold actualFirstProtectedJointMean432
    apply (actualFirstProtectedNormalizedMeanDifferentiable432
      (actualFirstFlatJointUnnormalized432 N D (0,D.zL,D.zR)) _).comp _
      (hf.differentiable (by simp) _)
    rw [←hp0,show actualFirstFlatJointUnnormalized432 N D (p 0)=1 from hM0]
    norm_num [Matrix.trace,Fin.sum_univ_two]
  have hDirect:HasDerivAt (fun t=>actualFirstProtectedJointMean432 N (fun _=>1) D (p t))
      (fderiv ℝ (actualFirstProtectedJointMean432 N (fun _=>1) D)
        (0,D.zL,D.zR) v) 0:=
    hMeanDiff.hasFDerivAt.comp_hasDerivAt_of_eq hp hp0.symm
  have hRead:=actualFirstColorCoeffHasDerivAt432 _ _ hDirect c
  have hEq:colorCoeff (fderiv ℝ (actualFirstProtectedJointMean432 N (fun _=>1) D)
        (0,D.zL,D.zR) v) c=
      colorCoeff (fderiv ℝ (actualFirstFlatJointUnnormalized432 N D)
        (0,D.zL,D.zR) v) c:=by
    rw [←hRead.deriv,←hNorm.deriv]
    rfl
  rw [hV A,hEq]
  unfold actualOrdinaryPredictorK1
  rw [←hUnnorm.deriv,fderiv_apply_one_eq_deriv]
  congr 1
  funext t
  unfold M p
  rw [actualFirstStationaryJointMeanExact432]
  rfl

/-- Actual measured H^-1 D_aY velocity is exactly the stationary
linear frame jet, from actual projected first H/G finite source.
No arbitrary numerical derivative receipt remains. -/
theorem actualFirstMeasuredFrameLinearJetExact432
    (W:ActualFramePairRoutes N.val I FrameOrder)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput N.val):
    actualFirstReferenceFrameVelocity432 N (fun _=>1) W 0 A=
      actualOrdinaryFrameLinearJet W A:=by
  rw [actualFirstReferenceFrameVelocityLinear432 N _ W 0 A
      (actualFrameYInputDifferentiable432 _ _ _),
    actualFrameFlatJacobianEqH0432 W C,
    Matrix.inv_eq_right_inv frameH0RightInverse,
    ←actualFrameInputDerivativeMulVec432 (fun _=>1) W 0 0 A]
  simp [actualOrdinaryFrameLinearJet,Matrix.neg_mulVec]

theorem actualFirstFlatMeasuredFrameVelocity432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hzL:D.zL=0)(hzR:D.zR=0):
    ActualFirstFlatMeasuredFrameVelocityReceipt432 N D:=by
  intro A
  unfold actualFirstProtectedJointVelocity432 actualFirstStationaryJointVelocity432
  rw [hzL,hzR,
    actualFirstMeasuredFrameLinearJetExact432 N _
      (actualOrderedFrameRouteCertificate D.rootL D.lift D.σL) A,
    actualFirstMeasuredFrameLinearJetExact432 N _
      (actualOrderedFrameRouteCertificate D.rootR D.lift D.σR) A]

/-- The actual protected measured and actual stationary K1 reads
on the same per-record finite hard input, with literal H/G and
positive normalization. Only the exact per-record K1→rootedBond
sample theorem remains in the separate Author source. -/
theorem actualFirstFlatMeasuredRootedReceiptFromStationary432
    (cutN:Paper.Lattice N)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hL:0<L)(hzL:D.zL=0)(hzR:D.zR=0)
    (hK:∀(A:ActualFrameInput N.val)(c:Fin 3),
      actualOrdinaryPredictorK1 L J
        (actualOrderedFrameTable D.rootL D.lift D.σL)
        (actualOrderedFrameTable D.rootR D.lift D.σR)
        (actualFirstRecordStationaryRoster432 N D) A c=
      actualFirstRecordRootedBondLinear432 D (fun e=>A (e,c))):
    ActualFirstFlatMeasuredRootedReceipt432 N cutN D:=by
  intro A c
  dsimp
  rw [actualFirstFlatMIDCopy432,
    actualFirstFlatReferencePredictor432 N cutN L J hL D hzL hzR,
    star_one,mul_one,
    actualFirstMeasuredStationaryMeanDerivative432 N D hL hzL hzR
      (actualFirstFlatMeasuredFrameVelocity432 N D hzL hzR),
    hK]

/-- Fully actual per-record measured rooted identity supplied by
literal H/G, exact stationary sample/mean and normalized Lie
derivative. No numerical K1 or differentiability premise. -/
theorem actualFirstFlatMeasuredRootedReceiptActual432
    (step:ActualOrdinaryHistoryStep)(cutN:Paper.Lattice N)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J)
    (hzL:D.zL=0)(hzR:D.zR=0):
    ActualFirstFlatMeasuredRootedReceipt432 N cutN D:=by
  apply actualFirstFlatMeasuredRootedReceiptFromStationary432 N cutN D
    step.hL hzL hzR
  intro A c
  exact actualFirstRecordStationaryK1Rooted432 step D A c

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstStationaryJointMeanExact432
#print axioms Step17Source.Occupied.HardTwo.actualFirstMeasuredStationaryMeanDerivative432
