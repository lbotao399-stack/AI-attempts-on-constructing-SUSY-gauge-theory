import ActualIntrinsicFirstRoleDecodeJan02
import ActualIntrinsicAbsoluteAssignmentDecodeJan02

/-! Combine the genuine intrinsic local first source and
absolute physical matching into the original numerical
assigned trace. No GB representative or global d. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualRecordPathAssignments851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{E K RawSeed Ticket Mark Chart:Type}
 [Fintype E][DecidableEq E][DecidableEq K][DecidableEq RawSeed][DecidableEq Ticket]
 [Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS"=>Slot M.val
local notation "FS"=>Slot N.val
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
local notation "Bs"=>Finset (SignedSlot FS)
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
local notation "Key"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(Exp×ℕ)))
variable (rows:List (Key×List (Option (Key×Bs×Finset Mark))))
local notation "keys"=>rows.map Prod.fst
local notation "mult"=>actualIntrinsicLocalMultiplicityJan02 D SLog keys
local notation "FirstData"=>ActualIntrinsicFirstRoleDataJan02
  (RawSeed:=RawSeed)(K:=K)(Ticket:=Ticket)(Basis:=Bs)(Mark:=Mark) D SLog keys
variable (W0:ActualOldResolvedWick432 N M Read)
local notation "OP"=>(actualOldResolvedOpen432 N M W0).bank
local notation "CP"=>(actualOldResolvedPair432 N M W0).bank
local notation "Label"=>ActualExplicitAbsoluteSlotLabelJan02 OP CP
variable (labels:List Label)
local notation "Al"=>actualExplicitAbsoluteIncomingSetJan02 OP CP labels
local notation "Cl"=>actualExplicitAbsoluteComparisonSetJan02 OP CP labels
variable (hRaw:∀p∈labels,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s))
variable (hSend:∀p∈labels,∀j q,p.2=.inr (.inl ⟨j,q⟩)→∃v∈labels,v.1=j)

/-- Direct original assigned trace from the genuine
decoded first role bundle. The sole cast is the checked
actual local incoming-basis equality. -/
def actualIntrinsicAssignedTraceFromDataJan02 (d:FirstData)
    (hA:Al=ActualExplicitProvenanceChainFiberJan02.basisUnion d.firstBasis):
    ActualIntrinsicLocalAssignedTraceJan02 (K:=K)(Optional:=Ticket)(Mark:=Mark)
      D SLog mult W0 where
  roles:=d.roles
  post:=d.post
  exponents:=d.exponents
  firstBasis:=d.firstBasis
  firstMarks:=d.firstMarks
  basisLength:=d.basisLength
  marksLength:=d.marksLength
  comparison:=Cl
  assignment:=hA ▸ actualIntrinsicAbsoluteAssignmentJan02 W0 labels hRaw hSend

/-- Recover only actual complete locally legal assigned
traces. An absent first record or mismatched physical A
is rejected, not assigned an arbitrary zero weight.
Run the exact original generatedMatch gate before numerical
read. Comparison-region physical eligibility remains separate. -/
def actualIntrinsicAssignedTraceDecodeJan02:
    Option (ActualIntrinsicLocalAssignedTraceJan02 (K:=K)(Optional:=Ticket)(Mark:=Mark)
      D SLog mult W0):=by
  classical
  exact do
    let d←actualIntrinsicFirstRoleDataJan02 D SLog rows
    if hA:Al=ActualExplicitProvenanceChainFiberJan02.basisUnion d.firstBasis then
      if actualIntrinsicAbsoluteInputLegalJan02 W0 labels then
        let q:=actualIntrinsicAssignedTraceFromDataJan02 D SLog rows W0 labels hRaw hSend d hA
        if actualOldValidBasisProvenance432
            (ActualExplicitProvenanceChainFiberJan02.basisUnion q.firstBasis)
            (ActualExplicitProvenanceChainFiberJan02.fromFirst q.firstBasis) ∧
          ActualExplicitProvenanceChainFiberJan02.valid
            (ActualExplicitProvenanceChainFiberJan02.basisUnion q.firstMarks)
            (ActualExplicitProvenanceChainFiberJan02.fromFirst q.firstMarks) ∧
          actualOldProvenancePhysicalMatch432 W0
            (ActualExplicitProvenanceChainFiberJan02.basisUnion q.firstBasis) q.comparison q.assignment then
          some q
        else none
      else none
    else none

/-- Final original comparison-basis eligibility on the actual
complete picked region raw word, before CAR and before
numerical coefficient evaluation. The actual region list is
in chronological order; original common-chart reverses it. -/
def actualIntrinsicAssignedTraceWithRegionsJan02
    (words:List (ActualOldPricedNumberedWord432 FS Read Chart))(z0:Chart):
    Option (ActualIntrinsicLocalAssignedTraceJan02 (K:=K)(Optional:=Ticket)(Mark:=Mark)
      D SLog mult W0):=by
  classical
  exact do
    let t←actualIntrinsicAssignedTraceDecodeJan02 D SLog rows W0 labels hRaw hSend
    let L:=actualIntrinsicLocalWordsJan02 words z0
    have hj:0<L.count:=by
      rw [actualIntrinsicLocalWordsCountJan02]
      decide
    if t.comparison⊆(L.raw ⟨0,hj⟩).toFinset then some t else none


end
end Step17Source.Occupied.Marked
