import ActualOldFiniteConnectorDQPhysical432
import ActualOldNativePathJetFlatRebound432
import ActualOldFlatProtectedMeanTangent432
/-! The exact finite connector-bank directional flat value is the original
rooted linear measured coefficient, for arbitrary input tangent b. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
open XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000
variable (N:ℕ+)[NeZero N.val]{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local notation "P" => ActualOldFiniteConnectorBank432 L J
local notation "Z" => FrameVec I
local notation "F" => P×(Z×Z)

theorem actualOldPhysicalBasedFlatBankJetZero432(r:Site N.val)(lift:I→LiftVector)(σ:FrameOrder)
    (b:ActualFrameInput N.val):
    actualOldPhysicalBasedBankJet432 (fun _=>1) r lift σ b 0=actualOldBasedFlatBank432 (I:=I):=by
  funext i j o k l
  unfold actualOldPhysicalBasedBankJet432 actualOldBasedFlatBank432
  rw [actualOldPathJetFlatZero432]

theorem actualOldFiniteConnectorFlatBankJetZero432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (b:ActualFrameInput N.val):
    actualOldFiniteConnectorPhysicalBankJet432 D (fun _=>1) b 0=
      actualOldFiniteConnectorFlatBank432 (L:=L) (J:=J):=by
  funext d i k l
  unfold actualOldFiniteConnectorPhysicalBankJet432 actualOldFiniteConnectorFlatBank432
  rw [actualOldPathJetFlatZero432]

theorem actualOldFiniteConnectorDQFlatRead432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(b:ActualFrameInput N.val)(c:Fin 3):
    let Q:F→Mat2:=fun p=>actualOldFiniteConnectorMean432 p.1 p.2.1 p.2.2 D.r0 D.member
    actualOldNormalizedMeanDirectionalColor432 Q (actualOldFiniteConnectorFlatBank432,(0,0))
      (actualOldFiniteConnectorPhysicalBankJet432 D (fun _=>1) b 1,(
        actualOldBasedVelocity432 actualOldBasedFlatBank432
          (actualOldPhysicalBasedBankJet432 (fun _=>1) D.rootL D.lift D.σL b 1) 0,
        actualOldBasedVelocity432 actualOldBasedFlatBank432
          (actualOldPhysicalBasedBankJet432 (fun _=>1) D.rootR D.lift D.σR b 1) 0)) c=
      actualFirstRecordRootedBondLinear432 D (fun e=>b (e,c)):=by
  let D0:ActualFirstProtectedBondRecord432 N (I:=I) L J:={D with zL:=0,zR:=0}
  have hn:actualFirstProtectedConnectorMean432 (fun _=>1) D0.rootL D0.rootR D0.lift D0.σL D0.σR
      0 D0.zL D0.zR D0.r0 L J D0.axis D0.member≠0:=by
    rw [←actualOldFiniteConnectorPhysicalMean432 D0,actualOldFiniteConnectorPhysicalBankZero432 D0 _ b,
      actualOldFiniteConnectorFlatBankJetZero432 N D0 b]
    change actualOldFiniteConnectorMean432 actualOldFiniteConnectorFlatBank432 0 0 D0.r0 D0.member≠0
    rw [actualOldFiniteConnectorMeanFlat432 hL]
    exact one_ne_zero
  have he:=actualOldFiniteConnectorDQPhysical432 N (fun _=>1) D0 b c hn
  dsimp only at he
  rw [actualOldFiniteConnectorFlatBankJetZero432 N D0 b,
    actualOldPhysicalBasedFlatBankJetZero432 N D0.rootL D0.lift D0.σL b,
    actualOldPhysicalBasedFlatBankJetZero432 N D0.rootR D0.lift D0.σR b] at he
  have h0:actualOldDirectProtectedGerm432 N (fun _=>1) D0 b 0=1:=by
    -- Direct evaluation independent of the input tangent.
    unfold actualOldDirectProtectedGerm432
    simp only [zero_smul,add_zero]
    rw [←actualOldFiniteConnectorPhysicalMean432 D0,actualOldFiniteConnectorPhysicalBankZero432 D0 _ b,
      actualOldFiniteConnectorFlatBankJetZero432 N D0 b]
    change actualFirstProtectedNormalizedMean432 (actualOldFiniteConnectorMean432 actualOldFiniteConnectorFlatBank432 0 0 D0.r0 D0.member)=1
    rw [actualOldFiniteConnectorMeanFlat432 hL]
    simp [actualFirstProtectedNormalizedMean432,Matrix.trace,Fin.sum_univ_two]
  unfold actualOldDirectProtectedColor432 at he
  rw [h0,star_one,mul_one,actualOldDirectProtectedFlatRootedDQ432 N hL D0 rfl rfl b c] at he
  exact he.symm
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFiniteConnectorDQFlatRead432
