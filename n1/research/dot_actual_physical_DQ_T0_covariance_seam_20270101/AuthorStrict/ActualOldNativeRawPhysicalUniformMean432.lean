import ActualOldNativeRawDecodedConnector432
import ActualOldRawPushWeightMean432
import ActualOldDirectReferenceDQCore432
import ActualOldNativeRawUniformThresholdSpec432
import ActualOldNativeRawSiteOKUniformUnique432

/-! True finite decoder multiplicities and literal physical sample
group bank at zero strike, no independent fitted Q. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualPredictorTrueMean851
  XuGap.ActualNativeQuaternionChord851
open XuGap.ActualRepairCompactAngle851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (a:Site M.val→TagA)(U:Config N.val)
variable
  (hmin:∀(y:Site M.val) (q:I→SU2),totalCost (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y))) (fun _=>1/24)
    (fun i=>actualFrameExpGroup (fun c=>T.z y (i,c)))≤
    totalCost (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y))) (fun _=>1/24) q)
  (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
def actualOldNativeRawQuaternionMatrixLinear432:EuclideanSpace ℝ (Fin 4)→ₗ[ℝ]Mat2 where
  toFun v:=quat (v 0) (v 1) (v 2) (v 3)
  map_add' v w:=by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quat,Complex.ofReal_add,PiLp.add_apply] <;> ring
  map_smul' t v:=by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quat,Complex.ofReal_mul,PiLp.smul_apply,
      Matrix.smul_apply,Complex.real_smul] <;> ring

theorem actualOldNativeRawQuaternionMatrixQVec432(u:SU2):
    actualOldNativeRawQuaternionMatrixLinear432 (qvec u)=fundamental u:=by
  rw [actualOldCompactQuaternionForm432 u]
  simp [actualOldNativeRawQuaternionMatrixLinear432,qvec]

theorem actualOldNativeRawQuaternionRadius432(v:EuclideanSpace ℝ (Fin 4)):
    (Matrix.trace (star (actualOldNativeRawQuaternionMatrixLinear432 v)*(actualOldNativeRawQuaternionMatrixLinear432 v))).re/2=‖v‖^2:=by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
  change (Matrix.trace (star (quat (v 0) (v 1) (v 2) (v 3))*quat (v 0) (v 1) (v 2) (v 3))).re/2=_
  simp [quat,Matrix.trace,Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two,
    Complex.mul_re,Complex.add_re,Complex.conj_re,Complex.conj_im]
  ring

section
variable (N0:ℕ+)
local instance : NeZero N0.val:=⟨N0.ne_zero⟩
variable {L0 J0:ℕ}
def actualOldNativePhysicalSampleGroup432(U:Config N0.val)
    (D:ActualFirstProtectedBondRecord432 N0 (I:=I) L0 J0)(d:ActualFirstVariableOffsetChoice L0 J0):SU2:=
  let x:=D.member d
  let pL:=actualOrderedLiftRoute D.σL (D.lift x)
  let pR:=actualOrderedLiftRoute D.σR (D.lift x)
  let pM:=List.replicate L0 (.inl D.axis : Step)
  (actualFrameExpGroup (fun c=>-D.zL (D.r0,c))*actualFrameExpGroup (fun c=>D.zL (x,c))*
      signedTransport U D.rootL pL)*
    signedTransport U (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L0 J0 d))) pM*
    (signedTransport U (endSigned D.rootR pR) (reverseGaugeRoute pR)*
      actualFrameExpGroup (fun c=>-D.zR (x,c))*actualFrameExpGroup (fun c=>D.zR (D.r0,c)))

theorem actualOldNativePhysicalSampleGroupRead432(U:Config N0.val)
    (D:ActualFirstProtectedBondRecord432 N0 (I:=I) L0 J0)(d:ActualFirstVariableOffsetChoice L0 J0):
    fundamental (actualOldNativePhysicalSampleGroup432 N0 U D d)=
      actualFirstProtectedRootFrameMatrix432 U D.rootL D.lift D.σL 0 D.zL D.r0 (D.member d)*
      actualFramePathMatrix U 0 (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L0 J0 d)))
        (List.replicate L0 (.inl D.axis))*
      actualFirstProtectedRootFrameInverse432 U D.rootR D.lift D.σR 0 D.zR D.r0 (D.member d):=by
  unfold actualOldNativePhysicalSampleGroup432 actualFirstProtectedRootFrameMatrix432
    actualFirstProtectedRootFrameInverse432
  dsimp
  simp only [fund_mul,actualFrameExpGroupMatrix,←actualOldRawFramePathGroupAtZero432,
    actualFramePathGroupRead432]


def actualOldNativePhysicalQuaternionAverage432(U:Config N0.val)
    (D:ActualFirstProtectedBondRecord432 N0 (I:=I) L0 J0):EuclideanSpace ℝ (Fin 4):=
  ∑d:ActualFirstVariableOffsetChoice L0 J0,
    (1/(L0:ℝ)^(4*J0)) • qvec (actualOldNativePhysicalSampleGroup432 N0 U D d)

theorem actualOldNativePhysicalQuaternionAverageMatrix432(U:Config N0.val)
    (D:ActualFirstProtectedBondRecord432 N0 (I:=I) L0 J0):
    actualOldNativeRawQuaternionMatrixLinear432 (actualOldNativePhysicalQuaternionAverage432 N0 U D)=
      actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR 0 D.zL D.zR D.r0 L0 J0 D.axis D.member:=by
  unfold actualOldNativePhysicalQuaternionAverage432 actualFirstProtectedConnectorMean432
  simp only [map_sum,map_smul,actualOldNativeRawQuaternionMatrixQVec432,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [actualOldNativePhysicalSampleGroupRead432]
  ext i j
  simp [Matrix.smul_apply,Complex.real_smul]
  <;> push_cast
end
local notation "D" => fun e=>actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM e

include hmin hδF hF
theorem actualOldNativeRawDecodedPhysicalSample432(e:Link M.val)
    (d:ActualFirstVariableOffsetChoice step.L step.J)
    (hm:member e (decode e d)=T.member d)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2)):
    rawConnector432 G U a e (decode e d)=actualOldNativePhysicalSampleGroup432 N U ((D) e) d:=by
  have hs:=actualOldNativeUniformThresholdSpec432
  obtain ⟨hsmall,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hδF hF
  have hUnique:∀(y:Site M.val),rawSiteOK432 G U y→∀h k:I→SU2,h T.r0=1→k T.r0=1→
    (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→
    (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→h=k:=by
    intro y hOK h k hr kr hh hk
    exact actualOldNativeRawSiteOKUniformUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y
      hδF actualOldNativeUniformRho432 hερ hsmall hBρ hBπ (hs.2.2.2 I) hOK h k hr kr hh hk
  rw [actualOldNativeRawDecodedConnectorRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a U hmin hUnique e d hm hL hR]
  unfold actualOldNativePhysicalSampleGroup432 actualOldNativeBasedLogRootRead432
  simp only [actualFirstSharedSiteBondRecord432]
  simp only [mul_inv_rev,actualOldFrameExpGroupNegInv432,inv_inv]
  rw [actualOldNativeSignedReverseTransport432]
  group

theorem actualOldNativeRawPhysicalMean432(e:Link M.val)
    (hm:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2)):
    rawBondAverage432 G U a e=actualOldNativePhysicalQuaternionAverage432 N U ((D) e):=by
  unfold rawBondAverage432 rawBondWeight432
  rw [actualOldRawPushWeightMean432]
  unfold actualOldNativePhysicalQuaternionAverage432
  apply Finset.sum_congr rfl
  intro d _
  rw [actualOldRawUniformOffsetWeight432]
  exact congrArg (fun q=> (1/(step.L:ℝ)^(4*step.J)) • qvec q)
    (actualOldNativeRawDecodedPhysicalSample432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a U
      hmin hδF hF e d (hm d) hL hR)

theorem actualOldNativeRawPhysicalNormalizedMean432(e:Link M.val)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (hm:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e):
    fundamental (rawPredictor432 G U a b hδQ e)=actualOldDirectReferencePredictorMatrix432 N U ((D) e):=by
  have he:=actualOldNativeRawPhysicalMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a U
    hmin hδF hF e hm hL hR
  have hn:=rawBondOKNonzero432 G U a e hδQ hBond
  unfold rawPredictor432 rawSelectedBond432
  simp only [dif_pos hBond]
  rw [←actualOldNativeRawQuaternionMatrixQVec432,normalizedGroupRead]
  rw [he]
  unfold normalizedVector
  rw [map_smul,actualOldNativePhysicalQuaternionAverageMatrix432]
  unfold actualOldDirectReferencePredictorMatrix432 actualFirstProtectedNormalizedMean432
  rw [←actualOldNativePhysicalQuaternionAverageMatrix432,actualOldNativeRawQuaternionRadius432,Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  ext i j
  simp [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawDecodedPhysicalSample432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPhysicalMean432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPhysicalNormalizedMean432
