import ActualOrdinaryJointCompletedQ432
import ActualOrdinaryA0RealPhysicalStationarity432

/-! Exact *ordinary-only* flagship physical row path, distinct from
the compound inherited `actualDiagonalHistory` donor. All actual
fine/coarse coordinates, full cover sums, channels, actual Q1/X/L0
and sampled predictors are unchanged. Only literal chosen bare
gauge-history base is different. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFlagshipBareA0Cell432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (r:LiftVector):FlatSymbol (Fin 4) (Fin 4):=
  actualOrdinaryCellSymbol step.L
    (fun l p=>actualRegularA0Alias (actualOrdinaryBareDiagonalHistory432 gaugeHs)
      step (fun μ=>(p μ:ℂ)) l) r

def actualFlagshipBareA0Kernel432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (x:Paper.Lattice N)(z:LiftVector)(i j:Fin 4):ℝ:=
  actualPhysicalFourierCoefficient
    (actualFlagshipBareA0Cell432 gaugeHs step
      (actualOrdinaryStationaryOffset step.L x)) z i j

def actualFlagshipBareA0432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (B:FirstStationaryPotential M):FirstStationaryPotential N:=
  fun e=>∑' z:LiftVector,∑ j:Fin 4,
    actualFlagshipBareA0Kernel432 gaugeHs step e.1.1 z e.1.2 j*
      B ((actualOrdinaryStationaryCoarseShift step.L e.1.1 z,j),e.2)

def actualFlagshipBareAtree432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (T:ActualStationaryPaperTree N)(B:FirstStationaryPotential M):
    FirstStationaryPotential N:=
  actualStationaryLinearTreeSlice T (actualFlagshipBareA0432 gaugeHs step B)

/-- Same exact physical cover Fourier normalization, literal bare
initial metric H=I, followed by actual ordinary history. -/
def actualFlagshipBareEllCoeff432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (z:LiftVector)(p q:HistTwo):ℝ:=
  actualPhysicalFourierCoefficient
    (restrictActualRealMomentum
      (actualEllSymbol (actualOrdinaryBareDiagonalHistory432 gaugeHs)
        row.σfine row.cdfine row.fineRoot)) z p q

def actualFlagshipBareEll0432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (F:ActualOrdinaryFineCurvature N):ActualOrdinaryFineCurvature N:=
  fun e=>∑' z:LiftVector,∑ q:HistTwo,
    actualFlagshipBareEllCoeff432 gaugeHs row z e.2.1 q*
      F (actualOrdinaryPeriodicLift e.1 z,q,e.2.2)

def actualFlagshipBareEll1432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:FirstStationaryPotential N)(F:ActualOrdinaryFineCurvature N):
    ActualOrdinaryFineCurvature N:=
  fun e=>∑' z:LiftVector,∑ q:HistTwo,
    actualFlagshipBareEllCoeff432 gaugeHs row z e.2.1 q*
      actualOrdinaryColorBracket
        (fun c=>actualStationaryLinearPathIntegral A c e.1 (canonicalRoute z))
        (fun c=>F (actualOrdinaryPeriodicLift e.1 z,q,c)) e.2.2

/-- The actual complete signed fine row and one actual coarse
noise row. The original gauge row is not modified again; only
its literal bare cumulative history is read. -/
def actualFlagshipBareJointPositiveRow432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (v:ActualJointTangent432 N M→ℝ):(ActualJointPositiveRow432 N M)→ℝ:=
  fun i=>match i with
  | .inl (h,.inl p)=>
    let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    let A:=actualOrdinarySignedPotential center h (fun e=>v (.inl e))
    actualOrdinaryStationaryChannelScale*Real.sqrt row.cdfine*actualOrdinaryStationaryF1 A p
  | .inl (h,.inr p)=>
    let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    let A:=actualOrdinarySignedPotential center h (fun e=>v (.inl e))
    actualOrdinaryStationaryChannelScale*
      actualFlagshipBareEll0432 gaugeHs row (actualOrdinaryStationaryF1 A) p
  | .inr b=>Real.sqrt step.κ*actualOrdinaryJointZ1_432 step data cutF read v b

def actualFlagshipBareJointPhysicalColumns432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF):
    Matrix (ActualJointPositiveRow432 N M) (ActualJointTangent432 N M) ℝ:=
  fun i j=>actualFlagshipBareJointPositiveRow432 gaugeHs step row data cutF read
    (actualJointPhysicalUnit432 j) i

def actualFlagshipBareJointq432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF):
    Matrix (ActualJointTangent432 N M) (ActualJointTangent432 N M) ℝ:=
  let L:=actualFlagshipBareJointPhysicalColumns432 gaugeHs step row data cutF read
  Lᵀ*L

def actualFlagshipBareJointCompletedQ432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF):
    Matrix (ActualJointTangent432 N M) (ActualJointTangent432 N M) ℝ:=
  let q:=actualFlagshipBareJointq432 gaugeHs step row data cutF read
  let L:=actualOrdinaryJointCompletionL432 step data cutF read
  q+Lᵀ*L

end Step17Source.Occupied.Marked
