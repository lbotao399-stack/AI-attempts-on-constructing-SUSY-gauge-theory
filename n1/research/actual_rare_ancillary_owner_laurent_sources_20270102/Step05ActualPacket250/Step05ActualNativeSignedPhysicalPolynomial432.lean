import Step05ActualNativeSignedAveragedTensor432
import Step05ActualNativeFineChannelTensorPolynomial432
import Step05ActualNativeFineQuarticChannelTensorPolynomial432
import Step05ActualNativePriorLeadingPolynomial432
import Step05ActualNativePriorQuarticPolynomial432

/-! The complete actual signed polynomial is exactly the same
signed-root tensor, using the original identical cut and center.
Separate direct and old bank readers avoid re-elaborating the full
physical stationary geometry during simple scalar normalization. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
variable (N:ℕ+)
local instance signedPolyNativeN:NeZero N.val:=⟨N.ne_zero⟩
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "H"=>RawTopOrdinarySignedChannel432

theorem rawTopNativeSignedFineP3Polynomial432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (cut center:RawTopOrdinaryCoordinate432 N)(V:RawTopPhysicalPotential432 N.val):
    rawTopOrdinaryFineP3_432 N steps row cut center V=
      rawTopNativeTensorPolynomial432 (rawTopNativeSignedAverageRootTensor432 N
        (rawTopNativeFineP3RootTensor432 steps row) cut center) (fun q:S=>V q.1 q.2):=by
  rw [rawTopNativeSignedAverageTensorPolynomial432]
  unfold rawTopOrdinaryFineP3_432
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  exact rawTopNativeActualFineP3ChannelPolynomial432 N J steps hA hJ κmin hmin hκ row hRow _

theorem rawTopNativeSignedFineP4Polynomial432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (cut center:RawTopOrdinaryCoordinate432 N)(V:RawTopPhysicalPotential432 N.val):
    rawTopOrdinaryFineP4_432 N steps row cut center V=
      rawTopNativeTensorPolynomial432 (rawTopNativeSignedAverageRootTensor432 N
        (rawTopNativeFineP4RootTensor432 steps row) cut center) (fun q:S=>V q.1 q.2):=by
  rw [rawTopNativeSignedAverageTensorPolynomial432]
  unfold rawTopOrdinaryFineP4_432
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  exact rawTopNativeActualFineP4ChannelPolynomial432 N J steps hA hJ κmin hmin hκ row hRow _

theorem rawTopNativeSignedPriorC3LeadingPolynomial432(u:ℝ)(hu:0<u)(old3:RawTopDirectC3Bank432)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)
    (cut center:RawTopOrdinaryCoordinate432 N)(V:RawTopPhysicalPotential432 N.val):
    rawTopDirectC3Leading432 N cut center old3 V=
      rawTopNativeTensorPolynomial432 (rawTopNativeSignedAverageRootTensor432 N
        (rawTopNativeActualC3PriorLeadingTensor432 (N:=N) old3) cut center) (fun q:S=>V q.1 q.2):=by
  rw [rawTopNativeSignedAverageTensorPolynomial432]
  unfold rawTopDirectC3Leading432
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  exact rawTopNativeActualPriorC3LeadingPolynomial432 N u hu old3 hOld3 _

theorem rawTopNativeSignedPriorC3QuarticPolynomial432(u:ℝ)(hu:0<u)(old3:RawTopDirectC3Bank432)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)
    (cut center:RawTopOrdinaryCoordinate432 N)(V:RawTopPhysicalPotential432 N.val):
    rawTopDirectC3Quartic432 N cut center old3 V=
      rawTopNativeTensorPolynomial432 (rawTopNativeSignedAverageRootTensor432 N
        (rawTopNativeActualC3PriorQuarticTensor432 (N:=N) old3) cut center) (fun q:S=>V q.1 q.2):=by
  rw [rawTopNativeSignedAverageTensorPolynomial432]
  unfold rawTopDirectC3Quartic432
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  exact rawTopNativeActualPriorC3QuarticPolynomial432 N u hu old3 hOld3 _

theorem rawTopNativeSignedPriorC4LeadingPolynomial432(u:ℝ)(hu:0<u)(old4:RawTopDirectC4Bank432)
    (hOld4:rawTopActualC4PriorWeighted432 old4 u)
    (cut center:RawTopOrdinaryCoordinate432 N)(V:RawTopPhysicalPotential432 N.val):
    rawTopDirectC4Leading432 N cut center old4 V=
      rawTopNativeTensorPolynomial432 (rawTopNativeSignedAverageRootTensor432 N
        (rawTopNativeActualC4PriorLeadingTensor432 (N:=N) old4) cut center) (fun q:S=>V q.1 q.2):=by
  rw [rawTopNativeSignedAverageTensorPolynomial432]
  unfold rawTopDirectC4Leading432
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  exact rawTopNativeActualPriorC4LeadingPolynomial432 N u hu old4 hOld4 _
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedFineP3Polynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedFineP4Polynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedPriorC3LeadingPolynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedPriorC3QuarticPolynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedPriorC4LeadingPolynomial432
