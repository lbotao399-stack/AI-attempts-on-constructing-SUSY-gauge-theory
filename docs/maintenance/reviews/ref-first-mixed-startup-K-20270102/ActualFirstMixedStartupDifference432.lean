import ActualFirstMixedRawCompulsory432
import ActualFirstRawTopFiniteFRegistry432
import ActualFirstTopPhysicalCRead432
import ActualFirstRawSignedProtectedEllTail432

/-! Literal original startup mask-difference numeric bank:
actual full old F/C on the true old good domain, not
curvature Taylor germ on a failed common hull. Original
selected merged K label list retained before exponentiation.
Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped Classical BigOperators
variable (N:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

abbrev ActualFirstStartupDifferenceKey432:=
  ActualFirstRawTopFPhysicalKey432 (N*2).val ⊕
  ((ActualClassicalC3CoverKey432 (N*2)×ActualStationaryHChannel) ⊕
   (ActualClassicalC4CoverKey432 (N*2)×ActualStationaryHChannel))

variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable (row:ActualOrdinaryRowConstants)(topMID:ActualFlagshipWilsonTopFamily432)
variable (U:Config (N*2).val)(ζ:ℂ)
variable (oldGood commonGood:ActualFirstStartupDifferenceKey432 N→Bool)

/-- Full numerical E source sign: -ζ F and +ζ C (subtracted
classical priors). One F 1/384; native physical C bank
already has exact signed H weight. Only evaluate when
actual old mask true and common false. -/
def actualFirstStartupDifferenceExponent432:
    ActualFirstStartupDifferenceKey432 N→ℂ
  | k=>if oldGood k && !commonGood k then
      match k with
      | .inl q=>-ζ*(1/384:ℂ)*
        (actualOldTopKeptResidualKeyValue432 row
          (sourceConfig (N*2) cutF (actualFirstRawTopPullField432 N cutF cutN U q.1))
          q.2.1 q.2.2.1 q.2.2.2:ℂ)
      | .inr (.inl q)=>ζ*actualOldPriorC3UnitValue432
        (actualFirstHardFinePhysicalC3Bank432 N row topMID cutN q)
        (actualNativeFieldToPaper (N*2) cutF U)
      | .inr (.inr q)=>ζ*actualOldPriorC4UnitValue432
        (actualFirstHardFinePhysicalC4Bank432 N row topMID cutN q)
        (actualNativeFieldToPaper (N*2) cutF U)
    else 0

/-- Every selected numbered original source label once. Its
own owner/failed test and original first divisor are retained
separately. Never turn each raw numerical label into a fresh
independent merged K. -/
def actualFirstStartupDifferenceList432 {K:Type}
    (selected:K→List (ActualFirstStartupDifferenceKey432 N))(i:K):List ℂ:=
  (selected i).map (actualFirstStartupDifferenceExponent432 N cutF cutN row topMID U ζ oldGood commonGood)

end Step17Source.Occupied.Marked
