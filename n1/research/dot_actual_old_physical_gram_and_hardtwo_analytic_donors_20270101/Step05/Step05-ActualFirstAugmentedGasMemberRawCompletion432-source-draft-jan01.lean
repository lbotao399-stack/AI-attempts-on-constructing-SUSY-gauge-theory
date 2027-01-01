import Step05ActualFirstAugmentedGasLocalUsedFiber432
import Step05ActualFirstCompleteThreeGridReadAgreement432
import Step05ActualHeldCompletionNested432

/-! Every member of the ORIGINAL augmented physical Γ uses the
same one local full Used coordinate completion. Restrict to the
member's actual raw+explicit Z read set only for evaluating the
previous physical locality theorem. The outside values supplied
to that restriction ARE the original full component completion.
The native nested completion identity restores exactly that
same raw physical U, not a new per-vertex draw. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked.CorrectedPair
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualCommonTreeGauge851
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable {I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (w:Windows I (Link (N*2).val×Fin 3))(A:Rows (Link (N*2).val×Fin 3) RR)
variable (g:ℝ)(Ubar UF:Config (N*2).val)(frozen:Link (N*2).val→Bool)
variable {FineCell CoarseCell:Type}(F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable {Seed K Optional:Type*}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (Bank:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))(n:ℕ)
local notation "Aug"=>actualWickAugmentedBank Bank n
local notation "Key"=>ActualSelectedGasKey Aug
variable (oldRead:ActualSelectedGasKey Bank→ActualOutputDecoratedRead N M)
variable (routeRead:Fin n→ActualOutputDecoratedRead N M)
variable (T:Key→ActualFirstCompleteSupportRecord432 N M (I:=I))
local notation "E"=>actualFirstCompatibleCommonFineExpansion432 N M F L
local notation "Comp"=>ActualFirstAugmentedGasPhysicalComponent432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T
local notation "zread"=>actualFirstAugmentedGasZRead432 N M L cutF cutN w F CF Bank n T
local notation "UsedC"=>actualFirstAugmentedGasLocalUsed432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T

theorem actualFirstAugmentedGasMemberUsedSubset432(c:Comp)(k:Key)(hk:k∈c.1):
    zread k⊆UsedC c:=by
  intro i hi
  exact Finset.mem_biUnion.mpr ⟨k,hk,hi⟩

theorem actualFirstAugmentedGasMemberRawCompletion432(c:Comp)(k:Key)(hk:k∈c.1)
    (z:UsedC c→ℝ)(u v:I→ℝ)(U:Config M.val)
    (gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
    (netF:FineCell→List(Site (N*2).val→SU2))(netC:CoarseCell→List(Site M.val→SU2))
    (KF KC:ℕ)(d0:ℝ)(χ:ℝ→ℝ):
    let U0:=actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion (UsedC c) z u)
    let U1:=actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion (UsedC c) z v)
    let V0:=actualFirstNativeMIDOfRaw432 N cutF cutN U0
    let V1:=actualFirstNativeMIDOfRaw432 N cutF cutN U1
    let Vs0:=actualFirstNativeMIDOfRaw432 N cutF cutN
      (actualOldScheduledReference432 U0 gf CF aF RF rankF netF KF)
    let Vs1:=actualFirstNativeMIDOfRaw432 N cutF cutN
      (actualOldScheduledReference432 U1 gf CF aF RF rankF netF KF)
    let Us:=actualOldScheduledReference432 U gc CC aC RC rankC netC KC
    let r:=(T k).reads
    (∀e∈actualFirstExpandedRaw432 N M E r,U0 e=U1 e)∧
    (∀e∈actualFirstCompleteMIDRaw432 N M E F r,V0 e=V1 e)∧
    (∀e∈actualFirstExpandedIncoming432 N M E r,Vs0 e=Vs1 e)∧
    (∀e∈actualFirstExpandedColumn432 N M E r,
      repairedFine L Us V0 (actualAuxiliaryUndoFrame V0 F) d0 χ e=
      repairedFine L Us V1 (actualAuxiliaryUndoFrame V1 F) d0 χ e)∧
    (∀e∈ActualFirstPhysicalRead432.compatibleSet N M r,
      commonFine L Us V0 Vs0 (actualAuxiliaryCommonForest F) d0 χ e=
      commonFine L Us V1 Vs1 (actualAuxiliaryCommonForest F) d0 χ e)∧
    (∀i∈(T k).explicitZ,
      actualHeldCompletion (UsedC c) z u i=actualHeldCompletion (UsedC c) z v i):=by
  let h:=actualFirstAugmentedGasMemberUsedSubset432 N M L cutF cutN w F CF CC
    Bank n oldRead routeRead T c k hk
  have hread:=actualFirstCompleteThreeGridReadAgreement432 N M w A g Ubar UF frozen
    cutF cutN F CF CC L (T k).reads (T k).guardRaw (T k).explicitZ
    (actualHeldRestriction432 (zread k) (UsedC c) h z)
    (actualHeldCompletion (UsedC c) z u) (actualHeldCompletion (UsedC c) z v)
    U gf gc aF aC RF RC rankF rankC netF netC KF KC d0 χ
  simpa only [actualHeldCompletionNested432] using hread

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstAugmentedGasMemberRawCompletion432
