import ActualOldSelectedComponentRestriction432

/-! Actual global selected component membership gives the full
physical raw/coarse/explicit-Z unions, and the single used
principal Gaussian marginal from the existing actual source.
No per-factor Gaussian and no numerical cancellation decides
component membership. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualRepairReferenceCell851 XuGap.ActualGeneratedSeedGeometry851
open Step17Source.Occupied.HardTwo XuGap.Sprint19
open Matrix MeasureTheory
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {E S:Type}{mult:E→ℕ}
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable {Raw Assigned Graph Contour Ratio Guard:Type}
local notation "Key" => ActualOldFullSelectedOccurrence432 D R Raw Assigned Graph Contour Ratio Guard
variable (T:ActualOldFullSelectedOccurrenceData432 (Raw:=Raw)(Assigned:=Assigned)
  (Graph:=Graph)(Contour:=Contour)(Ratio:=Ratio)(Guard:=Guard) D R)
variable [Fintype Key][DecidableEq Key]
variable {FineCell CoarseCell:Type}(L:ℕ)(F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=N.val)(Cell:=FineCell))(CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
local notation "Comp" => (ActualOldPhysicalOccurrenceGraph432 L F CF CC T.data).ConnectedComponent

def actualOldCompleteComponentMembers432(c:Comp):Finset Key:=
  Finset.univ.filter (fun i=>actualOldSelectedOccurrenceOwner432 D R T L F CF CC i=c)

def actualOldCompleteComponentRaw432(c:Comp):Finset (Link N.val):=
  (actualOldCompleteComponentMembers432 D R T L F CF CC c).biUnion
    (fun i=>ActualOldPhysicalRead432.fullRawSet (T.data i).reads F CF (T.data i).guardRaw)

def actualOldCompleteComponentCoarse432(c:Comp):Finset (Link M.val):=
  (actualOldCompleteComponentMembers432 D R T L F CF CC c).biUnion
    (fun i=>ActualOldPhysicalRead432.fullCoarseSet (T.data i).reads L CC (T.data i).guardCoarse)

def actualOldCompleteComponentSupport432(c:Comp):Finset (NativeSite M.val):=
  (actualOldCompleteComponentMembers432 D R T L F CF CC c).biUnion
    (fun i=>(T.data i).support L F CF CC)

/-- Original selected support graph gives exactly disjoint
complete physical supports for distinct components. -/
theorem actualOldCompleteComponentDisjoint432(c c':Comp)(hne:c≠c'):
    Disjoint (actualOldCompleteComponentSupport432 D R T L F CF CC c)
      (actualOldCompleteComponentSupport432 D R T L F CF CC c'):=by
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨i,hi,hyi⟩:=Finset.mem_biUnion.mp hy
  obtain ⟨j,hj,hyj⟩:=Finset.mem_biUnion.mp hy'
  have hc:actualOldSelectedOccurrenceOwner432 D R T L F CF CC i=c:=
    (Finset.mem_filter.mp hi).2
  have hc':actualOldSelectedOccurrenceOwner432 D R T L F CF CC j=c':=
    (Finset.mem_filter.mp hj).2
  exact hne (hc.symm.trans ((actualOldPhysicalOccurrenceOverlap432 L F CF CC T.data i j y hyi hyj).trans hc'))

section Used
variable {I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
/-- Explicit numerical Z operands come from all genuine
selected occurrences (ratio, score, tails, rows and guards),
not only raw-link sites. -/
def actualOldCompleteComponentZ432(c:Comp)(explicitZ:Key→Finset I):Finset I:=
  (actualOldCompleteComponentMembers432 D R T L F CF CC c).biUnion explicitZ

def actualOldCompleteComponentUsed432(c:Comp)
    (w:Windows I (Link N.val×Fin 3))(explicitZ:Key→Finset I):Finset I:=
  actualOldComponentCoordinates432 w (actualOldCompleteComponentRaw432 D R T L F CF CC c)
    (actualOldCompleteComponentZ432 D R T L F CF CC c explicitZ)

theorem actualOldCompleteComponentGaussian432(c:Comp)
    (w:Windows I (Link N.val×Fin 3))(A:Rows (Link N.val×Fin 3) RR)
    (explicitZ:Key→Finset I)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (hC:(w.cov A).PosDef)
    (z:actualOldCompleteComponentUsed432 D R T L F CF CC c w explicitZ→ℝ)
    (coeff:(actualOldCompleteComponentUsed432 D R T L F CF CC c w explicitZ→ℝ)→ℂ):
    let used:=actualOldCompleteComponentUsed432 D R T L F CF CC c w explicitZ
    (∫ u:{i:I // i∉used}→ℝ,coeff z*
      actualComplexDensity (y⁻¹ • (w.cov A)⁻¹) β
        (Sum.elim z u ∘ (actualUsedUnusedEquiv used).symm))=
      coeff z*actualComplexDensity (actualHeldLocalPrecision w A used y) β z:=by
  exact actualOldComponentGaussianFactor432 w A
    (actualOldCompleteComponentRaw432 D R T L F CF CC c)
    (actualOldCompleteComponentZ432 D R T L F CF CC c explicitZ)
    y hy β hβ hC z coeff
end Used
end
end Step17Source.Occupied.Marked
