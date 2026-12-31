import ActualFlagshipBareUncutP2Directional432
import ActualOrdinaryJointP3P4_432

/-! Ordinary-only physical cubic. Do not substitute the compound
actualDiagonalHistory donor. The full stored prior C3 bank is a
countable physical bank with its original rooted labels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open XuGap.ActualPhysicalFlatSymbolEntry851
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFlagshipBareJointFineP3_432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(A:FirstStationaryPotential N):ℝ:=
  (∑ h:ActualOrdinaryStationaryChannel,
    let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    let Ah:=actualOrdinarySignedPotential center h A
    let F1:=actualOrdinaryStationaryF1 Ah
    let F2:=actualOrdinaryStationaryF2 Ah
    let E1:=actualFlagshipBareEll0432 gaugeHs row F1
    let E2:=fun p=>actualFlagshipBareEll0432 gaugeHs row F2 p+
      actualFlagshipBareEll1432 gaugeHs row Ah F1 p
    ∑ p:Paper.Lattice N×HistTwo×Fin 3,row.cdfine*F1 p*F2 p+E1 p*E2 p)/
    (Fintype.card ActualOrdinaryStationaryChannel:ℝ)

/-- The exact physical homogeneous third coefficient of the
ordinary-only inside action: signed averaged fine row, one
centered physical soft bond, and actual already averaged prior C3.
The physical prior C4 has degree at least four. -/
def actualFlagshipBareJointP3_432 {Key:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(record:Key→ActualOrdinaryClassicalC3Record N)
    (v:ActualJointTangent432 N M→ℝ)(B:FirstStationaryPotential M):ℝ:=
  let A:FirstStationaryPotential N:=fun e=>v (.inl e)
  let χ:ActualJointCoarseFrame432 M→ℝ:=fun e=>v (.inr e)
  let n1:=actualOrdinaryJointNoiseJet432 step data cutF A χ B 0
  let n2:=actualOrdinaryJointNoiseJet432 step data cutF A χ B 1
  actualFlagshipBareJointFineP3_432 gaugeHs step row A+
    step.κ*(∑ b:ActualStationaryLink M×Fin 3,n1 b*n2 b)+
    actualOrdinaryClassicalC3LeadingComplete432 record A

/-- Exact physical unit-column force of the actual bare cubic;
old compound A0 is not a substitute. -/
def actualFlagshipBareJointStationaryForce432 {Key:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(record:Key→ActualOrdinaryClassicalC3Record N)
    (B:FirstStationaryPotential M):ActualJointTangent432 N M→ℝ:=
  let v:ActualJointTangent432 N M→ℝ:=Sum.elim
    (actualFlagshipBareA0432 gaugeHs step B) (fun _=>0)
  fun j=>fderiv ℝ (fun t:ℝ=>actualFlagshipBareJointP3_432 gaugeHs step row data cutF record
    (v+t • actualJointPhysicalUnit432 j) B) 0 1

end Step17Source.Occupied.Marked
