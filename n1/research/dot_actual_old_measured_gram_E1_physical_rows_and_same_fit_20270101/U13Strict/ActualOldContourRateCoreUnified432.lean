import ActualOldRegisterPositiveRowsUnified432
import ActualOldNativeScheduledNFourierReceipt432
import ActualOldUniformEllCoverRetry432

/-! Exact original rate receipt declarations from
ActualOldRegisteredMixedAbsoluteSums432 and
ActualOldRegisteredPhysicalFourierCaps432, isolated for the
unified positive-row namespace. No numerical changes. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)

def actualOldMixedCoeffWeight432(r:MidResidue step.L)(z:LiftVector)(a b:HistDoubledTwo):ℝ:=
  |actualPhysicalFourierCoefficient
    (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))) z a b|

local notation "Mn" => restrictActualRealMomentum (actualOrdinaryMn S step row)
local notation "Nsym" => restrictActualRealMomentum (actualOrdinaryN S step row)
local notation "Ell" => restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)
local notation "Ellc" => restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step)
  row.σout row.cdout row.outRoot)
variable (η Kf Kn Kcomp Kfine Kcoarse:ℝ)

structure ActualOldFourierContourRateReceipts432:Prop where
  ηpos:0<η
  fineNonneg:0≤Kf
  noiseNonneg:0≤Kn
  compNonneg:0≤Kcomp
  ellFineNonneg:0≤Kfine
  ellCoarseNonneg:0≤Kcoarse
  mf:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
      Kf/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ))
  mn:∀z a b,|actualPhysicalFourierCoefficient Mn z a b|≤Kn*Real.exp (-η*((canonicalRoute z).length:ℝ))
  comp:∀z a b,|actualPhysicalFourierCoefficient Nsym z a b|≤Kcomp*Real.exp (-η*((canonicalRoute z).length:ℝ))
  ellFine:∀z a b,|actualPhysicalFourierCoefficient Ell z a b|≤Kfine*Real.exp (-η*((canonicalRoute z).length:ℝ))
  ellCoarse:∀z a b,|actualPhysicalFourierCoefficient Ellc z a b|≤Kcoarse*Real.exp (-η*((canonicalRoute z).length:ℝ))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldFourierContourRateReceipts432
