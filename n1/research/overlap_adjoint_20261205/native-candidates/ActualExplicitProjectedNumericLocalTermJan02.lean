import ActualExplicitOwnerSelectionTraceJan02
import ActualExplicitNativeProvenanceFiberBridgeJan02
import ActualOldLaterSelectedProvenanceDirectRead432
import ActualOldSelectedGraphScalarBasisPrice432
import ActualOldOccupiedGuardedPriorBasisPrice432
import B7ActualOldComparisonPickedRegionReadRoster432

/-! Direct local receiver from actual projected original role,
picked-region and physical O/C source. A true local component
uses original member keys, not the pre-role skeleton. Its
postgraph and first divisor are reconstructed from those keys.
Source-only pending native dependency replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{E K Optional Seed Region Mark Chart:Type}
  [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional][DecidableEq Seed]
  [Fintype Mark][LinearOrder Mark][DecidableEq Region]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS"=>Slot M.val
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Out"=>SignedSlot NS
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
 [LinearOrder NS][LinearOrder Out][DecidableEq NS]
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
variable (mult:ActualStageExponentKey DP SP E→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
-- original global order and true member set from recomputed graph
variable (order:List Key)(members:Finset Key)
local notation "keys"=>order.filter (fun k=>k∈members)
local notation "Roles"=>keys.filterMap (actualOldComponentInheritedRole432 DP SP mult Bset Kset O)
local notation "Post"=>keys.map (actualOldSelectedPostRoleOfKey432 D SLog mult Bset Kset O)

def actualExplicitProjectedPostProductJan02(z:Chart):OldInheritedExt432 M.val:=
  (Post.map (actualOldSelectedPostRoleValue432 D SLog 1 z)).prod

def actualExplicitProjectedExponentOfKeyJan02 (k:Key):Option (ActualStageExponentKey DP SP E):=
  match k.val with
  | .inr (.inr (.inr ⟨e,_⟩))=>some e
  | _=>none

def actualExplicitProjectedFirstDivisorJan02:ℂ:=by
  classical
  exact ∏e:ActualStageExponentKey DP SP E,
    (((keys.filter (fun k=>actualExplicitProjectedExponentOfKeyJan02 D SLog mult Bset Kset O k=some e)).length.factorial:ℂ)⁻¹)

variable (z0:Chart)
variable (regions:List (Region×List(ActualOldPricedNumberedWord432 (Slot N.val) Read Chart)))
local notation "GlobalLw"=>actualOldDressedCommonChartWords432 (N:=N)(M:=M) z0 (regions.map Prod.snd)
variable (regionKey:Region→Key)

/-- Restrict the actual *picked physical words* in original reversed
order (not remeasure/refit a different region graph). Convert back to
chronological singleton-region list for the existing raw product. -/
def actualExplicitProjectedPickedWordsJan02(j:Fin GlobalLw.count):
    List (List(ActualOldPricedNumberedWord432 (Slot N.val) Read Chart)):=
  (((actualOldPickedRegionReadWordAt432 z0 regions j).picked.filter
      (fun p=>regionKey p.1∈members)).reverse.map (fun p=>[p.2]))
local notation "Lw" j=>actualOldDressedCommonChartWords432 (N:=N)(M:=M) z0
  (actualExplicitProjectedPickedWordsJan02 members z0 regions regionKey j)

variable (W0:ActualOldResolvedWick432 N M Read)(W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))
-- prior guarded values are the actual previous emitter on this same
-- physical Used chart, not a new read evaluator. Basis/mark firsts and
-- d are reconstructed via actual trace and native fiber receiver.
variable (prior:Chart→Prior)
variable (j:Fin GlobalLw.count)(jLocal:Fin (Lw j).count)
variable (A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)
variable (firstBasis:List Basis)(firstMarks:List (Finset Mark))
variable (I:Finset Mark)(odd:Mark→Bool)(out:Finset Out)

/-- Literally the original assigned scalar, actual local chosen
role chain, same local physical picked comparison raw word,
postgraph, O/C vector and first-incidence divisor. The trace
reconstruction and singleton count are separate source receipts. -/
def actualExplicitProjectedLocalAssignedReadJan02(z:Chart):ℂ:=
  actualOldLaterProvenanceAssignedRead432 DP SP mult Roles W0 W agree ho hc (Lw j)
    (fun _ _ _ _ _ z=>prior z) odd 1 (fun _=>actualExplicitProjectedFirstDivisorJan02 D SLog mult Bset Kset O order members)
    (actualExplicitProjectedPostProductJan02 D SLog mult Bset Kset O order members)
    I (ActualExplicitProvenanceChainFiberJan02.fromFirst firstMarks) out jLocal A C d
    (ActualExplicitProvenanceChainFiberJan02.fromFirst firstBasis) z

end
end Step17Source.Occupied.Marked
