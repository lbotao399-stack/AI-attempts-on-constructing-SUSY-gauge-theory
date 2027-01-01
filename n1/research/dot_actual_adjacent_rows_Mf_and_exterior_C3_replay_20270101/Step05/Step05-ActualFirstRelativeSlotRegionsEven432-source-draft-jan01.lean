import Step05ActualComparisonPhysicalGeneratorTermParity432
import Step05ActualFirstComparisonRegionCenteredComponentEven432
import B7ActualFirstCorrectedHeldRelativeSlotRegions432

/-! Actual corrected first appended relative-frame comparison list
contains only even original local gauge words. The prior selected
Duhamel list retains its own actual even generator receipt. -/
noncomputable section
namespace Step17Source.Occupied.Marked.CorrectedVariableAssembly
open Step17Source.Occupied.Marked
open Step17Source.Occupied.Marked.CorrectedPair Step17Source.Occupied.Marked.CorrectedFirst
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualCommonTreeGauge851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualLocalGaugeComparison851
open OriginalActualThreeListArgumentMatrices948
open Paper.ActualAuthorGeneratedExteriorRead432
open scoped BigOperators Matrix

variable {N M:ℕ+}{FineCell CoarseCell I R:Type}
 [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstRelativeHeldForestTermEven432
    (cut:Paper.Lattice N)(V Vs:Config N.val)
    (forest:ActualAuxiliaryForestPaths N.val)(x:Site N.val)
    (t:PhysicalComparisonTerm (Paper.Component N))
    (ht:t∈actualRelativeBankFromHeldForest cut V Vs forest x):
    t.2.length%2=0:=by
  unfold actualRelativeBankFromHeldForest localTerms at ht
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hu
  simpa [RelativeTreeOldBank.relativeReindexTerm] using
    actualOriginalLocalGaugeTermEven432 x (relTree V Vs (actualAuxiliaryCommonForest forest) x) k

theorem actualFirstRelativeSlotRegionsEven432
    (A:ActualFirstHeldPhysicalCoordinates N I R)
    (L:ℕ)(cutF:Paper.Lattice N)(U:Config M.val)
    (gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)(fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (S:Finset (Link N.val))
    (prior:List (List (PhysicalComparisonTerm (Slot N))))(z:A.used→ℝ)
    (hprior:∀q∈prior,∀t∈q,t.2.length%2=0):
    ∀q∈firstRelativeSlotRegions A L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest S prior z,
      ∀t∈q,t.2.length%2=0:=by
  intro q hq t ht
  unfold firstRelativeSlotRegions at hq
  rcases List.mem_append.mp hq with hp|hp
  · exact hprior q hp t ht
  · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hp
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    simpa [actualRelativePhysicalSlotTerm] using
      actualFirstRelativeHeldForestTermEven432 cutF _ _ forest x u hu

end Step17Source.Occupied.Marked.CorrectedVariableAssembly
#print axioms Step17Source.Occupied.Marked.CorrectedVariableAssembly.actualFirstRelativeSlotRegionsEven432
