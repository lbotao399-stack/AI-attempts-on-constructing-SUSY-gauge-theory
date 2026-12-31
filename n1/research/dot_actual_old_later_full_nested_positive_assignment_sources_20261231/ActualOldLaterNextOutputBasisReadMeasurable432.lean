import ActualOldLaterNextOutputBasisBank432

/-! Finite Borel closure for the literal all-choice next coefficient.
All chosen old subsets/current whole word and structural assignment
labels remain distinct. The term receipts must be on that exact choice,
not on its collapsed signed sum. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851
open scoped BigOperators
open MeasureTheory
noncomputable section
variable {N M:ℕ+}{E S K Mark Chart:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (O:ActualOldChronologicalInheritedOrder432 D R P)
variable (T:Chart→ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=S)(K:=K)(Mark:=Mark)(mult:=mult))
variable (W0:ActualOldResolvedWick432 N M Read)(W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local instance (i:K0)(j:Out):Fintype (OP.Path i j):=OP.finite i j
local instance (i j:K0):Fintype (CP.Path i j):=CP.finite i j
local instance (A C:Basis):
    Fintype (ActualOldLaterInheritedWickAssignment432 W0 A C):=by
  let key:=actualOldLaterInheritedThreeListKey432 A C
  letI (i:Fin _):Fintype (OpenOccurrence key OP i):=by
    letI : ∀out:Out,Fintype (OP.Path (key i) out):=fun out=>OP.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:K0):Fintype (CP.Path (key i) j):=CP.finite (key i) j
  unfold ActualOldLaterInheritedWickAssignment432 ActualPhysicalAssignment
  infer_instance

variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))


variable {Z:Type}[MeasurableSpace Z]

theorem actualOldLaterNextOutputBasisRead_measurable432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(G:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(out:Finset Out)(chart:Z→Chart)
    (hTerm:∀cs j A C d,
      Measurable (fun v:Z=>
        actualOutputCoefficient out (actualOldLaterInheritedMarkAssignedVector432 D R P O
          (T (chart v)) (W (chart v)) odd I h cs (Lw.word j (chart v)) A C
          (divisor (chart v)) (G (chart v))
          (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
            (ho (chart v)) (hc (chart v)) d)))) :
    Measurable (fun v:Z=>
      actualOldLaterNextOutputBasisRead432 D R P O T W0 W agree ho hc Lw
        odd h divisor G I out (chart v)):=by
  classical
  unfold actualOldLaterNextOutputBasisRead432
  induction (actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) O.keys.length) with
  | nil=>simp
  | cons cs css ih=>
    simp only [List.map_cons,List.sum_cons]
    apply Measurable.add _ ih
    apply Finset.measurable_sum
    intro j _
    apply Finset.measurable_sum
    intro A _
    apply Finset.measurable_sum
    intro C _
    apply Finset.measurable_sum
    intro d _
    exact hTerm cs j A C d

end
end Step17Source.Occupied.Marked
