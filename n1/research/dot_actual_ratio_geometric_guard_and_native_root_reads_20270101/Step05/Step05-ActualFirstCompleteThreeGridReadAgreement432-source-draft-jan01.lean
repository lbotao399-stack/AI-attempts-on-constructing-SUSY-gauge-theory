import Step05ActualFirstCompatibleCommonFineReadLocal432
import ActualOldCompleteExplicitReadAgreement432

/-! Complete actual first raw/MID/column/compatible/incoming/coarse
numerical read agreement under ONE actual raw+explicit Z local
completion. Same full original ξ cell schedule and ordered net;
no independent physical raw field for separate primitive roles.
The actual selected Ψ label/guard population is still the source
of r and guardRaw. This proves locality for that full read union. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Marked.CorrectedPair
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceSchedule851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualCommonTreeGauge851
open scoped BigOperators
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I RR FineCell CoarseCell:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (w:Windows I (Link (N*2).val×Fin 3))(A:Rows (Link (N*2).val×Fin 3) RR)
variable (g:ℝ)(Ubar UF:Config (N*2).val)(frozen:Link (N*2).val→Bool)
variable (cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
variable (F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))(L:ℕ)
variable (r:List (ActualFirstPhysicalRead432 N M))(guardRaw:Finset(Link (N*2).val))
variable (Zreads:Finset I)
local notation "D"=>actualFirstCompatibleCommonFineExpansion432 N M F L
local notation "S"=>actualFirstCompleteRawRead432 N M D cutF cutN F CF r guardRaw
local notation "Used"=>actualOldComponentCoordinates432 w S Zreads

def actualFirstNativeMIDOfRaw432(U:Config (N*2).val):Config N.val:=
  actualFirstRawMIDConfig432 N cutN (actualNativeFieldToPaper (N*2) cutF U)

theorem actualFirstNativeMIDOfRawLocal432(U V:Config (N*2).val)(e:Link N.val)
    (h:∀l∈actualFirstMIDHardReadSet432 N cutF cutN e,U l=V l):
    actualFirstNativeMIDOfRaw432 N cutF cutN U e=
      actualFirstNativeMIDOfRaw432 N cutF cutN V e:=by
  apply actualFirstMIDNativeLinkLocal432
  intro l hl
  simpa only [actualNativeFieldToPaper_reindex] using h l hl

theorem actualFirstCompleteThreeGridReadAgreement432
    (z:Used→ℝ)(u v:I→ℝ)(U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
    (netF:FineCell→List(Site (N*2).val→SU2))(netC:CoarseCell→List(Site M.val→SU2))
    (KF KC:ℕ)(d0:ℝ)(χ:ℝ→ℝ):
    let U0:=actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion Used z u)
    let U1:=actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion Used z v)
    let V0:=actualFirstNativeMIDOfRaw432 N cutF cutN U0
    let V1:=actualFirstNativeMIDOfRaw432 N cutF cutN U1
    let Vs0:=actualFirstNativeMIDOfRaw432 N cutF cutN
      (actualOldScheduledReference432 U0 gf CF aF RF rankF netF KF)
    let Vs1:=actualFirstNativeMIDOfRaw432 N cutF cutN
      (actualOldScheduledReference432 U1 gf CF aF RF rankF netF KF)
    let Us:=actualOldScheduledReference432 U gc CC aC RC rankC netC KC
    (∀e∈actualFirstExpandedRaw432 N M D r,U0 e=U1 e)∧
    (∀e∈actualFirstCompleteMIDRaw432 N M D F r,V0 e=V1 e)∧
    (∀e∈actualFirstExpandedIncoming432 N M D r,Vs0 e=Vs1 e)∧
    (∀e∈actualFirstExpandedColumn432 N M D r,
      repairedFine L Us V0 (actualAuxiliaryUndoFrame V0 F) d0 χ e=
      repairedFine L Us V1 (actualAuxiliaryUndoFrame V1 F) d0 χ e)∧
    (∀e∈ActualFirstPhysicalRead432.compatibleSet N M r,
      commonFine L Us V0 Vs0 (actualAuxiliaryCommonForest F) d0 χ e=
      commonFine L Us V1 Vs1 (actualAuxiliaryCommonForest F) d0 χ e)∧
    (∀i∈Zreads,actualHeldCompletion Used z u i=actualHeldCompletion Used z v i):=by
  intro U0 U1 V0 V1 Vs0 Vs1 Us
  have hu:∀l∈S,U0 l=U1 l:=fun l hl=>
    actualOldComponentRawAgreement432 w A g Ubar UF frozen S Zreads z u v l hl
  have hv:∀e∈actualFirstCompleteMIDRaw432 N M D F r,V0 e=V1 e:=by
    intro e he
    apply actualFirstNativeMIDOfRawLocal432
    intro l hl
    exact hu l (by
      unfold actualFirstCompleteRawRead432
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨e,he,hl⟩)))
  have hvs:∀e∈actualFirstExpandedIncoming432 N M D r,Vs0 e=Vs1 e:=by
    intro e he
    apply actualFirstNativeMIDOfRawLocal432
    intro l hl
    apply actualOldScheduledReferenceLocal432
    · intro q hq
      exact hu q (by
        unfold actualFirstCompleteRawRead432
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨l,Finset.mem_biUnion.mpr ⟨e,he,hl⟩,hq⟩))
    · intro x hx;rfl
  refine ⟨?_,hv,hvs,?_,?_,?_⟩
  · intro e he
    exact hu e (by
      unfold actualFirstCompleteRawRead432
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ he)))
  · intro e he
    apply actualFirstXReadLocal432
    · intro l hl
      exact hv l (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨e,he,List.mem_toFinset.mpr hl⟩))
    · intro l hl;rfl
  · intro e he
    apply actualFirstCompatibleCommonFineReadLocal432
    · intro l hl
      exact hv l (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨e,he,hl⟩)))
    · intro l hl
      exact hvs l (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨e,he,hl⟩))
    · intro l hl;rfl
  · intro i hi
    exact actualOldCompleteExplicitZAgreement432 w S Zreads z u v i hi

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstCompleteThreeGridReadAgreement432
