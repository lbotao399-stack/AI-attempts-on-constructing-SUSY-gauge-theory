import ActualOldBasedInputVelocityPhysicalTail432
import ActualOldPhysicalPathJetReentry432
import ActualOldOrderedFrameRouteCertificate432
import Mathlib.Analysis.Calculus.Deriv.Prod
/-! The original complete based pair bank can be read as one concatenated
closed physical signed path. Its exact directional derivative is the
existing pathJet, so local weak derivative estimates depend on path length,
not physical period. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
open XuGap.ActualNativePathEdit948
open XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "F" => ActualOldBasedMatrixBank432 I

theorem actualOldPhysicalPathAppend432(U:Config n)(a:ActualFrameInput n)(x:Site n)(p q:List Step):
    actualFramePathMatrix U a x (p++q)=
      actualFramePathMatrix U a x p*actualFramePathMatrix U a (endSigned x p) q:=by
  induction p generalizing x with
  | nil=>simp [actualFramePathMatrix,endSigned]
  | cons s p ih=>simp [actualFramePathMatrix,endSigned,ih,mul_assoc]

def actualOldPhysicalBasedClosedPath432(lift:I→LiftVector)(σ:FrameOrder)(i j:I)(o:FrameOrder):List Step:=
  actualOrderedLiftRoute σ (lift i)++actualOrderedLiftRoute o (lift j-lift i)++
    reverseGaugeRoute (actualOrderedLiftRoute σ (lift j))

theorem actualOldPhysicalBasedClosedPathRead432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (a:ActualFrameInput n)(i j:I)(o:FrameOrder):
    Matrix.of (actualOldPhysicalBasedBank432 U r lift σ a i j o)=
      actualFramePathMatrix U a r (actualOldPhysicalBasedClosedPath432 lift σ i j o):=by
  let W:=actualOrderedFrameTable r lift σ
  have cert:=actualOrderedFrameRouteCertificate r lift σ
  change actualFramePairMatrix U W a i j o=_
  unfold actualOldPhysicalBasedClosedPath432 actualFramePairMatrix
  rw [actualOldPhysicalPathAppend432,actualOldPhysicalPathAppend432,endSigned_append]
  dsimp [W,actualOrderedFrameTable]
  rw [actualOrderedRouteEndpoint r σ (lift i),actualOrderedRelativeEndpoint r o (lift i) (lift j),actualOrderedRouteEndpoint r σ (lift j)]

def actualOldPhysicalBasedBankJet432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (b:ActualFrameInput n)(k:ℕ):F:=
  fun i j o=>pathJet U (actualOldPhysicalLieInput432 b) r (actualOldPhysicalBasedClosedPath432 lift σ i j o) k

theorem actualOldPhysicalBasedBankZero432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (b:ActualFrameInput n):
    actualOldPhysicalBasedBank432 U r lift σ 0=actualOldPhysicalBasedBankJet432 U r lift σ b 0:=by
  funext i j o k l
  have h:=congrArg (fun A:Mat2=>A k l)
    (actualOldPhysicalBasedClosedPathRead432 U r lift σ 0 i j o)
  rw [←zero_smul ℝ b,actualOldPhysicalPathJetZero432] at h
  simpa [zero_smul,actualOldPhysicalBasedBankJet432] using h

theorem actualOldPhysicalBasedBankOne432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (b:ActualFrameInput n):
    HasDerivAt (fun t:ℝ=>actualOldPhysicalBasedBank432 U r lift σ (t • b))
      (actualOldPhysicalBasedBankJet432 U r lift σ b 1) 0:=by
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  rw [hasDerivAt_pi]
  intro o
  rw [hasDerivAt_pi]
  intro k
  rw [hasDerivAt_pi]
  intro l
  have h:=actualOldPhysicalPathJetOne432 U b r (actualOldPhysicalBasedClosedPath432 lift σ i j o) k l
  have he:(fun t:ℝ=>actualOldPhysicalBasedBank432 U r lift σ (t • b) i j o k l)=
      fun t:ℝ=>actualFramePathMatrix U (t • b) r (actualOldPhysicalBasedClosedPath432 lift σ i j o) k l:=by
    funext t
    exact congrArg (fun A:Mat2=>A k l) (actualOldPhysicalBasedClosedPathRead432 U r lift σ (t • b) i j o)
  rw [he]
  exact h

theorem actualOldPhysicalBasedVelocityJet432(N:ℕ+)[NeZero N.val](U:Config N.val)
    (r:Site N.val)(lift:I→LiftVector)(σ:FrameOrder)(b:ActualFrameInput N.val)(z:FrameVec I):
    actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable r lift σ) z b=
      actualOldBasedVelocity432 (actualOldPhysicalBasedBankJet432 U r lift σ b 0)
        (actualOldPhysicalBasedBankJet432 U r lift σ b 1) z:=by
  rw [←actualOldPhysicalBasedBankZero432]
  exact (actualOldBasedVelocityPhysicalRead432 N U r lift σ b _
    (actualOldPhysicalBasedBankOne432 U r lift σ b) z).symm
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBasedBankOne432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBasedVelocityJet432
