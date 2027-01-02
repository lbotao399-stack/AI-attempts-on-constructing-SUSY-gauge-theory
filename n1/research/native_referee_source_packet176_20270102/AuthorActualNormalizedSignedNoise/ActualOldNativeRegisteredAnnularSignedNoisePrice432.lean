import ActualOldNativeRegisteredHeldPullFixedCore432
import ActualOldNativeAllChannelCopiedAffineRows432
import ActualOldRegisteredOrdinaryInputCoreUnified432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
open Filter Set
open XuGap.ActualPhysicalRowsBuild851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
set_option maxHeartbeats 2000000
noncomputable section
attribute [local instance] Classical.propDecidable
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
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
local notation "H"=>ActualOldNativeAffineChannel432
variable (Ts:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)(h:H)(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "U0"=>centeredReplica (n:=N.val) step.L V
local notation "Us"=>actualOldNativeAffineSignedField432 U0 h
local notation "Gs"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (Ts h) axialDecode member decode δF δQ Cn

/-- Rebind the same actual registered six-row noise residual at the
held endpoint, using the exact physical signed predictor endpoint
identities. The latter are local successful read equality and the
literal T0 signed predictor law, not arbitrary independent Q. The
original copied M/ellc carry is unchanged at fixed V. -/
theorem actualOldNativeRegisteredAnnularSignedNoisePrice432
    (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (Uheld:Config N.val)(Qbar Qheld:Config M.val)(R:ℕ)(e:RegisteredBond M.val)(c:Fin 3)
    (w:ActualFrameInput N.val)
    (hQ0:actualOldNativeAffineSignedField432 Qbar h e=rawPredictor432 Gs Us a β hδQ e)
    (hQ1:actualOldNativeAffineSignedField432 Qheld h e=rawPredictor432 Gs
      (actualOldNativeAffineSignedField432 (actualOldPhysicalInsertedField432 U0 w) h) a β hδQ e)
    (C:ℝ)
    (hTaylor:|colorCoeff (fundamental (actualOldNativeAffineSignedField432 V h e*
        (rawPredictor432 Gs (actualOldNativeAffineSignedField432
          (actualOldPhysicalInsertedField432 U0 w) h) a β hδQ e)⁻¹)) c-
      colorCoeff (fundamental (actualOldNativeAffineSignedField432 V h e*
        (rawPredictor432 Gs Us a β hδQ e)⁻¹)) c+
      ∑q:ActualOldDirectCol432 N,w q*actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) Ts V h e c q|≤C):
    let X0:=registeredOrdinaryInput S step row v Us Us (actualOldNativeAffineSignedField432 V h)
      (actualOldNativeAffineSignedField432 Qbar h) R
    let X1:=registeredOrdinaryInput S step row v (actualOldNativeAffineSignedField432 Uheld h) Us
      (actualOldNativeAffineSignedField432 V h) (actualOldNativeAffineSignedField432 Qheld h) R
    let r0:=X0.eval.noise (e,c)-pull X0.eval (.inr (e,c))
    let r1:=X1.eval.noise (e,c)-pull X1.eval (.inr (e,c))
    let affine:=r0-Real.sqrt step.κ*
      (∑q:ActualOldDirectCol432 N,w q*actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) Ts V h e c q)
    |r1-affine|≤Real.sqrt step.κ*C:=by
  intro X0 X1 r0 r1 affine
  have hp:pull X1.eval (.inr (e,c))=pull X0.eval (.inr (e,c)):=
    actualOldNativeRegisteredHeldPullFixed432 S step row v (actualOldNativeAffineSignedField432 Uheld h)
      Us Us (actualOldNativeAffineSignedField432 V h) (actualOldNativeAffineSignedField432 Qheld h)
      (actualOldNativeAffineSignedField432 Qbar h) R (.inr (e,c))
  let f0:=colorCoeff (fundamental (actualOldNativeAffineSignedField432 V h e*
        (rawPredictor432 Gs Us a β hδQ e)⁻¹)) c
  let f1:=colorCoeff (fundamental (actualOldNativeAffineSignedField432 V h e*
        (rawPredictor432 Gs (actualOldNativeAffineSignedField432
          (actualOldPhysicalInsertedField432 U0 w) h) a β hδQ e)⁻¹)) c
  let J:=∑q:ActualOldDirectCol432 N,w q*actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) Ts V h e c q
  have hf0:X0.eval.noise (e,c)=Real.sqrt step.κ*f0:=by
    change Real.sqrt step.κ*curvature (actualOldNativeAffineSignedField432 V h e*
      (actualOldNativeAffineSignedField432 Qbar h e)⁻¹) c=_
    rw [hQ0]
    rfl
  have hf1:X1.eval.noise (e,c)=Real.sqrt step.κ*f1:=by
    change Real.sqrt step.κ*curvature (actualOldNativeAffineSignedField432 V h e*
      (actualOldNativeAffineSignedField432 Qheld h e)⁻¹) c=_
    rw [hQ1]
    rfl
  have he:r1-affine=Real.sqrt step.κ*(f1-f0+J):=by
    unfold r1 affine r0 J
    rw [hp,hf0,hf1]
    ring
  rw [he,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left hTaylor (Real.sqrt_nonneg _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredAnnularSignedNoisePrice432
