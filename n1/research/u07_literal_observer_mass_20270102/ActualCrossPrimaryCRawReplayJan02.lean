import ActualCrossPrimaryPriorGuardReplayJan02
import ActualOldC234RawGuardCallbacksJan02
import ActualExplicitCUnitReadJan02

/-! Actual long/failed raw C worker across primary sectors.
True complete original declared X, allPotentialU and actual
hard roster compare on local active presence. Regular layer
does not transfer to a rough unadmitted short branch. Keep
unit C2 vs beta C3/C4 and actual raw Good conditional. -/
namespace Step17Source.Occupied.ExplicitRawC234Jan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I J R Q:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J][Fintype R]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (A':ActualOrdinaryHeldPhysicalCoordinates N J R)
variable (z:A.used→ℝ)(z':A'.used→ℝ)
variable (G:ActualCRawGuardGeometry A (Q:=Q))(G':ActualCRawGuardGeometry A' (Q:=Q))(q:Q)
variable (hX:G.support q=G'.support q)
variable (hU:G.allPotentialU q=G'.allPotentialU q)
variable (hmask:∀e∈G.allPotentialU q,(∃i:I,(A.w.loc i).1=e)↔(∃j:J,(A'.w.loc j).1=e))
variable (hr:∀e∈G.allPotentialU q,A.rawNative z e=A'.rawNative z' e)
variable (ha:∀e∈G.allPotentialU q,∀c,actualCOuterHeldA A z (e,c)=actualCOuterHeldA A' z' (e,c))

theorem actualCrossCRawHardRosterJan02:
    actualCRawHardLinks A G q=actualCRawHardLinks A' G' q:=by
  classical
  ext e
  simp only [actualCRawHardLinks,Finset.mem_filter,←hU]
  exact and_congr_right (hmask e)

theorem actualCrossCRawGoodJan02(t:ℝ):
    actualCRawGood A G t q z=actualCRawGood A' G' t q z':=by
  unfold actualCRawGood
  rw [←hX]
  apply actualOldOccupiedIncomingGoodReadEq432
  intro e he
  exact hr e (G.goodReadsIn q he)

theorem actualCrossCRawHardJan02(χhard:Link N.val→ℝ→ℝ):
    actualCRawHard A G χhard q z=actualCRawHard A' G' χhard q z':=by
  unfold actualCRawHard
  rw [←actualCrossCRawHardRosterJan02 A A' G G' q hU hmask]
  exact actualCrossPriorHardProductJan02 A A' z z' (actualCRawHardLinks A G q) χhard
    (fun e he=>ha e (Finset.mem_filter.mp he).1)

/-- Original complete based numerical source read equality
is supplied by exact actualFreshCRecordUnitReadEqJan02. Its
complete route plus face/prefix list is included in the
literal G.numerical/allPotentialU, not just its endpoints.
C2 scale=1 and C3/C4 scale=beta kept as original. -/
theorem actualCrossCRawUnitJan02(cut:Paper.Lattice N)(R0:ActualCScalarRecord N)
    (hnum:∀e∈actualFreshCNumerical cut (actualCScalarFreshGeometry R0),e∈G.numerical q):
    actualCOuterUnitValue R0 (actualNativeFieldToPaper N cut (A.rawNative z))=
      actualCOuterUnitValue R0 (actualNativeFieldToPaper N cut (A'.rawNative z')):=by
  apply actualFreshCRecordUnitReadEqJan02 cut R0
  intro e he
  exact hr e (G.numericalIn q (hnum e he))

end
end Step17Source.Occupied.ExplicitRawC234Jan02
