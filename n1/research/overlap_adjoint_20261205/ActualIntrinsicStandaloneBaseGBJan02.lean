import ActualIntrinsicHeaderAssignedReplayJan02
import ActualStandaloneOutsideMandatoryRoleExtensionJan02
import ActualExplicitBranchUsedPopulationJan02
import ActualExplicitOriginalRegionIdentityExtensionJan02

/-! Direct standalone local leaf to original global BaseGB core.
The full canonical physical W0 and region source already include
all actual Bad(V); adding B owners changes only the mandatory
selected key roster. Their global physical region ordinal is
the existing generated identity when not local. The original
full selected branch admission gate still consumes actual
reported region raw equality, K packing, and true stage geometry.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRecordPathAssignments851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open ActualExplicitProvenanceChainFiberJan02
noncomputable section
variable {N M:ℕ+}{E K RawSeed Owner Ticket Mark Chart:Type}
 [Fintype E][DecidableEq E][DecidableEq K][DecidableEq RawSeed]
 [DecidableEq Owner][DecidableEq Ticket][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS"=>Slot M.val
local notation "FS"=>Slot N.val
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
local notation "Basis"=>Finset (SignedSlot FS)
variable [LinearOrder FS][LinearOrder (SignedSlot FS)]
 [LinearOrder NS][LinearOrder (SignedSlot NS)][DecidableEq NS]
variable (D SLog:ActualHeldPathFamily Chart NS NS)
local notation "DP"=>D.shape
local notation "SP"=>SLog.shape
local instance : Fintype (ActualPostGraphKey DP):=by
  letI:∀i j:NS,Fintype (DP.Path i j):=DP.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SP):=by
  letI:∀i:NS,Fintype (SP.Path i i):=fun i=>SP.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey DP):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SP):=Classical.decEq _
local notation "Exp"=>ActualStageExponentKey DP SP E
local notation "Code"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(Exp×ℕ)))
variable (rows:List (Code×List (Option (Code×Basis×Finset Mark))))
local notation "mult"=>actualIntrinsicLocalMultiplicityJan02 D SLog (rows.map Prod.fst)
variable (actualOwners:Finset Owner)(rawOwner:Owner→Finset RawSeed)
local notation "BK"=>actualIntrinsicDecodedBsetJan02 D SLog rows actualOwners rawOwner
local notation "KK"=>actualIntrinsicDecodedKsetJan02 D SLog rows
local notation "OO"=>actualIntrinsicDecodedOsetJan02 D SLog rows
variable (header:ActualIntrinsicStaticLocalHeaderJan02 D SLog rows actualOwners rawOwner)
variable (W0:ActualOldResolvedWick432 N M Read)
local notation "OP"=>(actualOldResolvedOpen432 N M W0).bank
local notation "CP"=>(actualOldResolvedPair432 N M W0).bank
local notation "Label"=>ActualExplicitAbsoluteSlotLabelJan02 OP CP
variable (labels:List Label)
local notation "A0"=>actualExplicitAbsoluteIncomingSetJan02 OP CP labels
local notation "C0"=>actualExplicitAbsoluteComparisonSetJan02 OP CP labels
local notation "Q"=>ActualIntrinsicLocalAssignedTraceJan02 (K:=K)(Optional:=Ticket)(Mark:=Mark) D SLog mult W0
local notation "Roles"=>header.keys.filterMap (actualOldComponentInheritedRole432 DP SP mult BK KK OO)

variable (data:ActualIntrinsicHeaderAssignedDataJan02 D SLog rows actualOwners rawOwner header W0 labels)
local notation "a"=>basisUnion data.value.firstBasis
local notation "b"=>data.value.comparison
local notation "bs"=>fromFirst data.value.firstBasis
local notation "cs"=>fromFirst data.value.firstMarks
local notation "I0"=>basisUnion data.value.firstMarks
variable (globalOrder:List (ActualSelectedGasKey (actualOccupiedSelectedBank mult actualOwners KK OO)))
local notation "GlobalKey"=>ActualSelectedGasKey (actualOccupiedSelectedBank mult actualOwners KK OO)
local notation "GlobalRoles"=>globalOrder.filterMap
  (actualOldComponentInheritedRole432 DP SP mult actualOwners KK OO)
local notation "LocalRole"=>actualOldComponentInheritedRole432 DP SP mult BK KK OO

private theorem headerBsub:BK⊆actualOwners:=Finset.filter_subset _ _
local notation "e"=>actualStandaloneCompletionKeyJan02 DP SP mult BK actualOwners KK OO
  (headerBsub D SLog rows actualOwners rawOwner)
variable (rank:GlobalKey→ℕ)
variable (hglobal:∀k:GlobalKey,k∈globalOrder)
variable (hsG:globalOrder.Pairwise (fun a b=>rank a<rank b))
variable (hsL:header.keys.Pairwise (fun a b=>rank (e a)<rank (e b)))

theorem actualIntrinsicStandaloneGlobalRolesJan02:GlobalRoles=Roles:=by
  apply actualStandaloneCompletionRoleListJan02 DP SP mult BK actualOwners KK OO
    (headerBsub D SLog rows actualOwners rawOwner)
  exact actualStandaloneCompletionFixedRankOrderJan02 DP SP mult BK actualOwners KK OO
    (headerBsub D SLog rows actualOwners rawOwner) rank globalOrder header.keys hglobal
    (actualIntrinsicStaticLocalHeaderAllJan02 D SLog rows actualOwners rawOwner header) hsG hsL

variable (wordCount:ℕ)(j0:Fin wordCount)
local notation "Rlen"=>GlobalRoles.length
local notation "roleEq"=>actualIntrinsicStandaloneGlobalRolesJan02 D SLog rows actualOwners rawOwner
  header globalOrder rank hglobal hsG hsL

theorem actualIntrinsicStandaloneBasisLenJan02:bs.length=Rlen:=by
  rw [roleEq]
  exact actualIntrinsicHeaderBasisChainLengthJan02 D SLog rows actualOwners rawOwner header W0 labels data
theorem actualIntrinsicStandaloneMarkLenJan02:cs.length=Rlen:=by
  rw [roleEq]
  exact actualIntrinsicHeaderMarkChainLengthJan02 D SLog rows actualOwners rawOwner header W0 labels data

local notation "hbs"=>actualIntrinsicStandaloneBasisLenJan02 D SLog rows actualOwners rawOwner
  header W0 labels data globalOrder rank hglobal hsG hsL
local notation "hcs"=>actualIntrinsicStandaloneMarkLenJan02 D SLog rows actualOwners rawOwner
  header W0 labels data globalOrder rank hglobal hsG hsL

/-- EXACT original BaseGB type, without selecting an outside
global admitted branch. The original rare-choice fiber is
attached separately after its actual remote recipe. All
mandatory B sources are Unit, and none adds a numbered
basis/marked slot. -/
def actualIntrinsicStandaloneBaseGBJan02:
    (GlobalKey→Unit) × (ActualExplicitBranchKeyJan02 W0 wordCount Rlen ×
      (Fin Rlen→Finset Mark×Finset Mark)):=
  (fun _=>(),⟨j0,a,b,data.value.assignment,fun i=>bs.get (Fin.cast hbs.symm i)⟩,
    fun i=>cs.get (Fin.cast hcs.symm i))

private theorem standaloneChainOfFn {T:Type}(xs:List T)(n:ℕ)(h:xs.length=n):
    List.ofFn (fun i:Fin n=>xs.get (Fin.cast h.symm i))=xs:=by
  subst n
  exact List.ofFn_get xs

theorem actualIntrinsicStandaloneBaseBasisListJan02:
    List.ofFn (fun i:Fin Rlen=>bs.get (Fin.cast hbs.symm i))=bs:=
  standaloneChainOfFn bs Rlen hbs

theorem actualIntrinsicStandaloneBaseMarkListJan02:
    List.ofFn (fun i:Fin Rlen=>cs.get (Fin.cast hcs.symm i))=cs:=
  standaloneChainOfFn cs Rlen hcs

/-- Original admission's structural proof fields. The
comparison set was selected from the actual local regions,
and adjoining outside original identity words leaves its
raw coverage unchanged. No outside global solution witness. -/
theorem actualIntrinsicStandaloneBasePhysicalMatchJan02:
    actualOldProvenancePhysicalMatch432 W0 a b data.value.assignment:=
  data.matchExact

theorem actualIntrinsicStandaloneBaseLocalValidityJan02:
    actualOldValidBasisProvenance432 a bs∧bs.length=Rlen∧
      cs.length=Rlen∧valid I0 cs:=by
  exact ⟨data.basisValid,hbs,hcs,data.markValid⟩
end
end Step17Source.Occupied.Marked
