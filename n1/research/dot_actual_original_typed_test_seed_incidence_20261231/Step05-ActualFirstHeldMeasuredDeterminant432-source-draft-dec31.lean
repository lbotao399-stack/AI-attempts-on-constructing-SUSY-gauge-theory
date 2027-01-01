import Step05ActualFirstHeldCopiedDeterminant432
import ActualFirstAllChannelMeasuredAffineTable432

/-! Actual first paired determinant selected and same-tag flat input
tables are built from the literal measured protected predictor T,
not independent dF/dQ or numerical reference. Exact Gram re-entry to
already constructed physical first selected Windows. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851
variable (N M:ℕ+)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {I Seed Z:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "H" => ActualFirstSignedChannel432
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {cutN:Paper.Lattice N}{centerMID:Paper.Lattice N}{Ucopy:Paper.GaugeField (N*2)}
variable (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN centerMID Ucopy)
variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(v:ActualPhysicalRowScalars)
variable (cutFine:Paper.Lattice (N*2))(cutOut centerOut:Paper.Lattice M)
variable (W:Paper.GaugeField M)(R:ℕ)
variable (hUnit:∀b:B,∃u:Paper.SU2,u.val=
  actualFirstMeasuredReferencePredictorMatrix432 N M T actualFirstIdentityChannel432 b)
variable (sites:Seed→Finset(NativeSite M.val))(r:ℝ)(radius:ℕ)(tree:FineLink N→Bool)
variable (frozen:FineCol N→ℝ)

def actualFirstHeldMeasuredDeterminant432:
    ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)(H:=H)(Z:=Z) :=
  let Q:=actualFirstMeasuredPhysicalPredictor432 N M cutOut T hUnit
  let XC:=actualFirstSignedCopiedInput432 N M hard soft step v cutFine cutN cutOut
    centerMID centerOut Ucopy W Q R
  let FC:=actualFirstSignedDF432 N M cutFine centerMID Ucopy XC
  let QC:=actualFirstSignedDQ432 N M centerMID Ucopy (actualFirstMeasuredReferenceDQ432 N M T)
  let PF:=actualFirstSignedFineParentPotential432 N cutFine centerMID R
  let PB:=actualFirstSignedNoiseParentPotential432 N M centerMID
    (actualFirstMeasuredReferencePotentialB432 N M T)
  let U0:=Paper.trivialField (N*2)
  let W0:=Paper.trivialField M
  let X0:=actualFirstSignedCopiedInput432 N M hard soft step v cutFine cutN cutOut
    centerMID centerOut U0 W0 W0 R
  let F0:=actualFirstSignedDF432 N M cutFine centerMID U0 X0
  let Q0:=actualFirstSignedDQ432 N M centerMID U0 (actualFirstMeasuredFlatReferenceDQ432 N M T)
  actualFirstHeldCopiedDeterminant432 N M sites cutN r radius tree frozen XC FC QC PF PB X0 F0 Q0 PF PB

theorem actualFirstHeldMeasuredDeterminantSelectedGram432 (z:Z):
    actualFirstHeldSelectedDetGram432 N M step.L
      (actualFirstHeldMeasuredDeterminant432 N M T hard soft v cutFine cutOut centerOut W R hUnit
        sites r radius tree frozen) z=
    actualFirstMeasuredSelectedGram432 N M hard soft v cutFine cutOut centerOut W
      (actualFirstMeasuredPhysicalPredictor432 N M cutOut T hUnit) R (fun _=>1/384)
      T sites r tree radius frozen:=rfl

theorem actualFirstHeldMeasuredDeterminantReferenceGram432:
    actualFirstHeldReferenceDetGram432 N M step.L
      (actualFirstHeldMeasuredDeterminant432 N M T hard soft v cutFine cutOut centerOut W R hUnit
        sites r radius tree frozen (Z:=Z))=
    actualFirstMeasuredFlatGram432 N M hard soft v cutFine cutOut centerOut R
      (fun _=>1/384) T r radius tree:=rfl

theorem actualFirstHeldMeasuredDeterminantConst432
    (e:FineLink N)(z z':Z):
    actualFirstHeldDeterminantValue432 N M step.L
      (actualFirstHeldMeasuredDeterminant432 N M T hard soft v cutFine cutOut centerOut W R hUnit
        sites r radius tree frozen) z (.localPair e)=
    actualFirstHeldDeterminantValue432 N M step.L
      (actualFirstHeldMeasuredDeterminant432 N M T hard soft v cutFine cutOut centerOut W R hUnit
        sites r radius tree frozen) z' (.localPair e):=rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldMeasuredDeterminantConst432
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldMeasuredDeterminantSelectedGram432
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldMeasuredDeterminantReferenceGram432
