import ActualFirstProtectedReferenceDQ432
import ActualFirstFlatPredictorHarmonic432

/-! Exact actual per-bond protected record specializes the original
compiled native linear rootedBond gradient and full-lift harmonic
formula. Actual D.rootSpacing and true common ordered J-box
membership establish connector endpoints; pair orders and weights
are the exact original ordered frame table. No arbitrary Q1 matrix. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948
open scoped BigOperators
variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {L J:ℕ}

/-- Actual reference frame site labels, same exact finite lift
roster at each true root. -/
def actualFirstRecordLeftSite432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(x:I):Site N.val:=
  endSigned D.rootL (canonicalRoute (D.lift x))
def actualFirstRecordRightSite432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(x:I):Site N.val:=
  endSigned D.rootR (canonicalRoute (D.lift x))

theorem actualFirstRecordLeftRoot432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J):
    actualFirstRecordLeftSite432 D D.r0=D.rootL:=by
  unfold actualFirstRecordLeftSite432
  rw [D.rootLift]
  have hz:canonicalRoute 0=[]:=by simp [canonicalRoute,axisRoute]
  rw [hz];rfl

theorem actualFirstRecordRightRoot432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J):
    actualFirstRecordRightSite432 D D.r0=D.rootR:=by
  unfold actualFirstRecordRightSite432
  rw [D.rootLift]
  have hz:canonicalRoute 0=[]:=by simp [canonicalRoute,axisRoute]
  rw [hz];rfl

/-- Every actual J-fold sample has exactly the same lifted offset
at the two true endpoint patches. Actual rootSpacing therefore
proves physical connector endpoint, without deduplication or
arbitrary representative. -/
theorem actualFirstRecordConnectorEnd432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (d:ActualFirstVariableOffsetChoice L J):
    endSigned (actualFirstRecordLeftSite432 D (D.member d))
      (List.replicate L (.inl D.axis))=actualFirstRecordRightSite432 D (D.member d):=by
  unfold actualFirstRecordLeftSite432 actualFirstRecordRightSite432
  rw [←endSigned_append,←D.rootSpacing,←endSigned_append]
  apply actualSameLiftEnd
  intro μ
  simp only [List.count_append]
  omega

/-- Exact original normalized 1/L^(4J) finite ordered sample mean. -/
theorem actualFirstRecordOffsetWeight432 (hL:0<L):
    (∑d:ActualFirstVariableOffsetChoice L J,(1:ℝ)/(L:ℝ)^(4*J))=1:=by
  have hcard:Fintype.card (ActualFirstVariableOffsetChoice L J)=L^(4*J):=by
    simp [ActualFirstVariableOffsetChoice,Fintype.card_pi,pow_mul]
  rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
  push_cast
  have h:(L:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hL)
  field_simp

/-- Literal original compiled first linear rooted predictor formula
on this actual protected bond's two chosen patch records. Analytic
identity with K1 follows actual complete-pair frame derivative and
normalized quaternion mean first tangent, separate native binding. -/
def actualFirstRecordRootedBondLinear432 (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:Cochain N.val):ℝ:=
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  rootedBond WL.site WR.site WL.pair WR.pair WL.weight WR.weight
    D.r0 D.r0 D.member D.member (fun _=>List.replicate L (.inl D.axis))
    (fun _=>(1:ℝ)/(L:ℝ)^(4*J)) A

/-- The exact actual ordered table provides every premise of the
already compiled rooted gradient theorem, including true root
membership and physical connector endpoint. -/
theorem actualFirstRecordRootedBondGradient432 (hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(u:Site N.val→ℝ):
    actualFirstRecordRootedBondLinear432 D (gradient u)=u D.rootR-u D.rootL:=by
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let CL:=actualOrderedFrameRouteCertificate D.rootL D.lift D.σL
  let CR:=actualOrderedFrameRouteCertificate D.rootR D.lift D.σR
  have hc:∀d:ActualFirstVariableOffsetChoice L J,
      endSigned (WL.site (D.member d)) (List.replicate L (.inl D.axis))=
        WR.site (D.member d):=actualFirstRecordConnectorEnd432 D
  have h:=rootedBondGradient WL.site WR.site WL.pair WR.pair WL.weight WR.weight
    CL.weightNormalized CR.weightNormalized CL.pairEnds CR.pairEnds
    D.r0 D.r0 D.member D.member (fun _=>List.replicate L (.inl D.axis))
    (fun _=>(1:ℝ)/(L:ℝ)^(4*J)) (actualFirstRecordOffsetWeight432 (J:=J) hL) hc u
  change actualFirstRecordRootedBondLinear432 D (gradient u)=
    u (actualFirstRecordRightSite432 D D.r0)-u (actualFirstRecordLeftSite432 D D.r0) at h
  rw [actualFirstRecordRightRoot432,actualFirstRecordLeftRoot432] at h
  exact h

/-- Same actual flat record also gives the full harmonic constant
response for a straight lift of L units; all frame effects cancel
by identical true offsets. A gradient and harmonic sum can then
be treated by the linearity of the compiled rootedBond formula. -/
theorem actualFirstRecordRootedBondHarmonic432 (hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(c:Fin 4→ℝ):
    actualFirstRecordRootedBondLinear432 D (fun e=>c e.2)=L*c D.axis:=by
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let CL:=actualOrderedFrameRouteCertificate D.rootL D.lift D.σL
  let CR:=actualOrderedFrameRouteCertificate D.rootR D.lift D.σR
  let d:LiftVector:=Pi.single D.axis (L:ℤ)
  have hpathL:∀x y o μ,signedNet (WL.pair x y o) μ=D.lift y μ-D.lift x μ:=by
    intro x y o μ
    exact actualOrderedLiftNet o (D.lift y-D.lift x) μ
  have hpathR:∀x y o μ,signedNet (WR.pair x y o) μ=D.lift y μ-D.lift x μ:=hpathL
  have hconn:∀i:ActualFirstVariableOffsetChoice L J,
      signedNet (List.replicate L (.inl D.axis))=d:=by
    intro i
    have hp:List.replicate L (.inl D.axis)=axisRoute D.axis (L:ℤ):=by
      simp [axisRoute]
    rw [hp]
    funext μ
    rw [axisRoute_net]
    simp [d,Pi.single_apply,eq_comm]
  have h:=actualRootedBondHarmonic432 WL.site WR.site WL.pair WR.pair WL.weight WR.weight
    CL.weightNormalized CR.weightNormalized D.lift D.lift hpathL hpathR
    D.r0 D.r0 D.member D.member (fun _=>List.replicate L (.inl D.axis))
    (fun _=>(1:ℝ)/(L:ℝ)^(4*J)) (actualFirstRecordOffsetWeight432 (J:=J) hL)
    d D.rootLift D.rootLift (fun _=>rfl) hconn c
  change actualFirstRecordRootedBondLinear432 D (fun e=>c e.2)=actualHarmonicPair432 c d at h
  simpa [actualHarmonicPair432,d,Pi.single_apply,mul_comm] using h

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRecordConnectorEnd432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRecordRootedBondGradient432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRecordRootedBondHarmonic432
