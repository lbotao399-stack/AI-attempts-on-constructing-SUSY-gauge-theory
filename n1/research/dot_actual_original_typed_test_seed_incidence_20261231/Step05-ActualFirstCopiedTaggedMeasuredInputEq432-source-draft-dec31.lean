import Step05ActualFirstHeldMeasuredDeterminant432
import Step05ActualFirstHeldRawTaggedPhysicalBank432

/-! Same literal copied Input, once actual raw tagged predictor equals
actual measured protected physical mean. Align exact signed pivots
centerMID=cutN+1 and centerOut=cutOut+1, no assumed hard parity
covariance. Both matrix and field source are identical. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
variable {N M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualFirstNativePaperRoundtrip432 (P:ℕ+)(cut:Paper.Lattice P)
    (U:Paper.GaugeField P):
    actualNativeFieldToPaper P cut (sourceConfig P cut U)=U:=by
  funext e
  simp [sourceConfig,actualNativeFieldToPaper,
    show ∀u:Paper.SU2,HeldHaar.ownerLink (sourceLink u)=u from HeldHaar.ownerSourceMulEquiv.left_inv]

theorem actualFirstRawCopiedInputMeasuredEq432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))(W Q:Paper.GaugeField M)
    (Qnative:Config M.val)(hQ:Qnative=sourceConfig M cutOut Q)(R:ℕ):
    (fun h=>registeredFirstInput N M hard soft step v cutFine cutN
      (sourceConfig (N*2) cutFine (actualFirstSignedFinePullFieldAt432 N h (cutN+1) Ucopy))
      (sourceConfig (N*2) cutFine (actualFirstSignedFinePullFieldAt432 N h (cutN+1) Ucopy))
      (actualOldOrdinarySignedNativeField432 M cutOut (sourceConfig M cutOut W) h)
      (actualOldOrdinarySignedNativeField432 M cutOut Qnative h) R)=
    actualFirstSignedCopiedInput432 N M hard soft step v cutFine cutN cutOut
      (cutN+1) (cutOut+1) Ucopy W Q R:=by
  subst Qnative
  funext h
  simp [actualFirstSignedCopiedInput432,actualOldOrdinarySignedNativeField432,
    actualFirstNativePaperRoundtrip432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawCopiedInputMeasuredEq432
