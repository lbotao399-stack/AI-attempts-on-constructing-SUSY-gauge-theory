import ActualIntrinsicLocalGuardedPriorJan02
import ActualOldLaterSelectedProvenanceDirectRead432
import ActualOldSelectedGraphScalarBasisPrice432
import ActualExplicitOriginalRegionOrdinalJan02
import ActualExplicitNativeProvenanceFiberBridgeJan02

/-! Actual assigned algebraic numerator specified directly by
one immutable selected local trace. No p:GB, Group, signature,
globalOrder or original global witness. Reconstruct original
numbered first basis/mark suffixes locally, one actual picked
region word per local physical region, original D/SL product
and one real first divisor. The actual finite physical path,
guard, region/source decoder must provide these chosen
records from the intrinsic label. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{E K Optional Mark Chart:Type}
  [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional]
  [Fintype Mark][LinearOrder Mark]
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
local notation "ExpKey"=>ActualStageExponentKey DP SP E
variable (mult:ExpKey→ℕ)
local notation "Role"=>ActualOldComponentInheritedRole432 (K:=K) (Optional:=Optional) DP SP mult
local notation "PostRole"=>ActualOldSelectedPostRole432 D SLog
variable (W0:ActualOldResolvedWick432 N M Read)
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))

/-- Actual intrinsic local source record. The original physical
decoder fixes this ordered list from the original numbered
keys (including zero bases/marks and identity post roles).
Its physical exponent occurrence list counts copies once.
No value/nonzero constraint used to choose any label. -/
structure ActualIntrinsicLocalAssignedTraceJan02 where
  roles:List Role
  post:List PostRole
  exponents:List ExpKey
  firstBasis:List Basis
  firstMarks:List (Finset Mark)
  basisLength:firstBasis.length=roles.length
  marksLength:firstMarks.length=roles.length
  comparison:Basis
  assignment:ActualOldLaterInheritedWickAssignment432 W0
    (ActualExplicitProvenanceChainFiberJan02.basisUnion firstBasis) comparison

variable (q:ActualIntrinsicLocalAssignedTraceJan02 (K:=K) (Optional:=Optional) (Mark:=Mark) D SLog mult W0)

/-- Exact first exponent divisor on the actual local list.
One original exponent label's repeated copies stay in the
same rooted component (proved separately). -/
def actualIntrinsicLocalFirstDivisorJan02:ℂ:=by
  classical
  exact ∏e:ExpKey,(((q.exponents.filter fun a=>a=e).length.factorial:ℂ)⁻¹)

/-- Actual ordered original post D/SL expression; other
roles are identity with no numerical field factor. -/
def actualIntrinsicLocalPostJan02(z:Chart):OldInheritedExt432 M.val:=
  (q.post.map (actualOldSelectedPostRoleValue432 D SLog 1 z)).prod

-- The chronological list contains exactly the actual one
-- chosen word of each local original physical region.
variable (words:List (ActualOldPricedNumberedWord432 (Slot N.val) Read Chart))(z0:Chart)
def actualIntrinsicLocalWordsJan02:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart):=
  actualOldDressedCommonChartWords432 (N:=N)(M:=M) z0 (words.map (fun w=>[w]))

theorem actualIntrinsicLocalWordsCountJan02:
    (actualIntrinsicLocalWordsJan02 words z0).count=1:=by
  unfold actualIntrinsicLocalWordsJan02 actualOldDressedCommonChartWords432
  rw [←List.map_reverse]
  exact actualExplicitOriginalSingletonRowsJan02 z0 words.reverse

variable (W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
variable (prior:Chart→Prior)

/-- Direct actual original assigned read on this immutable
local trace, with no global representative. The guarded
prior must be the actual previous emitted source on the
physical raw field, as actualIntrinsicPriorGuardGeometry
and original actualOldOccupiedPhysicalGuardedPrior specify.
All Wick signs and local basis read delegated to the exact
original provenance assigned read. -/
def actualIntrinsicLocalAssignedReadJan02(odd:Mark→Bool)(out:Finset Out)(z:Chart):ℂ:=
  let Lw:=actualIntrinsicLocalWordsJan02 words z0
  have hj:0<Lw.count:=by rw [actualIntrinsicLocalWordsCountJan02];decide
  actualOldLaterProvenanceAssignedRead432 DP SP mult q.roles W0 W agree ho hc Lw
    (fun _ _ _ _ _ z=>prior z) odd 1 (fun _=>actualIntrinsicLocalFirstDivisorJan02 D SLog mult W0 q)
    (actualIntrinsicLocalPostJan02 D SLog mult W0 q)
    (ActualExplicitProvenanceChainFiberJan02.basisUnion q.firstMarks)
    (ActualExplicitProvenanceChainFiberJan02.fromFirst q.firstMarks)
    out ⟨0,hj⟩ (ActualExplicitProvenanceChainFiberJan02.basisUnion q.firstBasis)
    q.comparison q.assignment (ActualExplicitProvenanceChainFiberJan02.fromFirst q.firstBasis) z

end
end Step17Source.Occupied.Marked
