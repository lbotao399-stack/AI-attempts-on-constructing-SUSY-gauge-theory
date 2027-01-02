import ActualOldPhysicalPathJetReentry432
import ActualOldFiniteConnectorBank432
import Mathlib.Analysis.Calculus.Deriv.Prod
/-! Each finite connector-bank matrix is the exact one of the three
original physical paths. Its zeroth/first jet comes from the same true
stored reads. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000
variable {N:ℕ+}[NeZero N.val]{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local notation "P" => ActualOldFiniteConnectorBank432 L J
variable (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
def actualOldFiniteConnectorPathStart432(d:ActualFirstVariableOffsetChoice L J)(i:Fin 3):Site N.val:=
  if i=0 then D.rootL else if i=1 then endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d))
  else endSigned D.rootR (actualOrderedLiftRoute D.σR (D.lift (D.member d)))

def actualOldFiniteConnectorPathRoute432(d:ActualFirstVariableOffsetChoice L J)(i:Fin 3):List Step:=
  if i=0 then actualOrderedLiftRoute D.σL (D.lift (D.member d))
  else if i=1 then List.replicate L (.inl D.axis)
  else reverseGaugeRoute (actualOrderedLiftRoute D.σR (D.lift (D.member d)))

def actualOldFiniteConnectorPhysicalBank432(U:Config N.val)(a:ActualFrameInput N.val):P:=
  fun d i=>actualFramePathMatrix U a (actualOldFiniteConnectorPathStart432 D d i) (actualOldFiniteConnectorPathRoute432 D d i)

def actualOldFiniteConnectorPhysicalBankJet432(U:Config N.val)(b:ActualFrameInput N.val)(k:ℕ):P:=
  fun d i=>pathJet U (actualOldPhysicalLieInput432 b) (actualOldFiniteConnectorPathStart432 D d i)
    (actualOldFiniteConnectorPathRoute432 D d i) k

theorem actualOldFiniteConnectorPhysicalMean432(U:Config N.val)(a:ActualFrameInput N.val)(zL zR:FrameVec I):
    actualOldFiniteConnectorMean432 (actualOldFiniteConnectorPhysicalBank432 D U a) zL zR D.r0 D.member=
      actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR a zL zR D.r0 L J D.axis D.member:=by
  unfold actualOldFiniteConnectorMean432 actualFirstProtectedConnectorMean432
  apply congrArg (fun M:Mat2=>(1/(L:ℂ)^(4*J)) • M)
  apply Finset.sum_congr rfl
  intro d _
  have h0:Matrix.of (actualOldFiniteConnectorPhysicalBank432 D U a d 0)=
    actualFramePathMatrix U a D.rootL (actualOrderedLiftRoute D.σL (D.lift (D.member d))):=by rfl
  have h1:Matrix.of (actualOldFiniteConnectorPhysicalBank432 D U a d 1)=
    actualFramePathMatrix U a (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d)))
      (List.replicate L (.inl D.axis)):=by rfl
  have h2:Matrix.of (actualOldFiniteConnectorPhysicalBank432 D U a d 2)=
    actualFramePathMatrix U a (endSigned D.rootR (actualOrderedLiftRoute D.σR (D.lift (D.member d))))
      (reverseGaugeRoute (actualOrderedLiftRoute D.σR (D.lift (D.member d)))):=by rfl
  unfold actualOldFiniteConnectorSample432 actualFirstProtectedRootFrameMatrix432 actualFirstProtectedRootFrameInverse432
  rw [h0,h1,h2]
  simp only [mul_assoc]

theorem actualOldFiniteConnectorPhysicalBankZero432(U:Config N.val)(b:ActualFrameInput N.val):
    actualOldFiniteConnectorPhysicalBank432 D U 0=actualOldFiniteConnectorPhysicalBankJet432 D U b 0:=by
  funext d i k l
  have hh:=congrArg (fun M:Mat2=>M k l) (actualOldPhysicalPathJetZero432 U b
    (actualOldFiniteConnectorPathStart432 D d i) (actualOldFiniteConnectorPathRoute432 D d i))
  simpa only [actualOldFiniteConnectorPhysicalBank432,actualOldFiniteConnectorPhysicalBankJet432,zero_smul] using hh

theorem actualOldFiniteConnectorPhysicalBankOne432(U:Config N.val)(b:ActualFrameInput N.val):
    HasDerivAt (fun t:ℝ=>actualOldFiniteConnectorPhysicalBank432 D U (t • b))
      (actualOldFiniteConnectorPhysicalBankJet432 D U b 1) 0:=by
  rw [hasDerivAt_pi]
  intro d
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro k
  rw [hasDerivAt_pi]
  intro l
  exact actualOldPhysicalPathJetOne432 U b (actualOldFiniteConnectorPathStart432 D d i)
    (actualOldFiniteConnectorPathRoute432 D d i) k l
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFiniteConnectorPhysicalMean432
#print axioms Step17Source.Occupied.HardTwo.actualOldFiniteConnectorPhysicalBankOne432
