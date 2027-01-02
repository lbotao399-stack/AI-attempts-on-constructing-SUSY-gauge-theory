import ActualIntrinsicPhysicalAssignedJan02
import ActualIntrinsicPriorHardNonzeroJan02

/-! Direct selected local assigned exterior coefficient
nonzero implies each selected E/K protector nonzero.
No summed coefficient sign, no assumption of all-depth
positivity. Same actual chronological assigned product.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualExteriorCoefficientRead851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{I RR E K Optional Mark Q PriorRead:Type}
 [Fintype I][DecidableEq I][Fintype RR][Fintype E][DecidableEq E]
 [DecidableEq K][DecidableEq Optional][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS"=>Slot M.val
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
local notation "Out"=>SignedSlot NS
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
 [LinearOrder NS][LinearOrder Out][DecidableEq NS]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
local notation "Chart"=>A.used→ℝ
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
variable (Klocal:Finset K)
variable (guard:ActualIntrinsicPriorGuardJan02 A (fun e:E=>mult (.inl e)) Klocal)
local notation "R"=>actualIntrinsicPriorGuardGeometryJan02 A (fun e:E=>mult (.inl e)) Klocal guard
variable (t:ℝ)(χhard χint:Link N.val→ℝ→ℝ)
variable (margin:∀c z,R.remote c=true→
  actualOldOccupiedIntProduct432 A χint (R.Eint c) z≠0→
  actualOldOccupiedIncomingGood432 (A.rawNative z) t (R.ESupport c)=true∧
  actualOldOccupiedHardProduct432 A χhard (R.Ehard c) z=1)
variable (P:Config N.val→ActualOldEmittedPhysicalRoleSource432
  (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))
variable (W0:ActualOldResolvedWick432 N M Read)
variable (q:ActualIntrinsicLocalAssignedTraceJan02 (K:=K) (Optional:=Optional) (Mark:=Mark) D SLog mult W0)
variable (words:List (ActualOldPricedNumberedWord432 (Slot N.val) Read Chart))(z0:Chart)
variable (W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
variable (odd:Mark→Bool)(out:Finset Out)(z:Chart)
local notation "Prior"=>actualOldOccupiedPhysicalGuardedPrior432 A (fun e:E=>mult (.inl e)) R
  t χhard χint margin P z
local notation "Assigned"=>actualIntrinsicPhysicalAssignedJan02 A D SLog mult Klocal guard t χhard χint
  margin P W0 q words z0 W agree ho hc odd out z
open ActualExplicitProvenanceChainFiberJan02

/-- The actual assigned read is one chosen inherited exterior
provenance, not an unresolved sum over role settings. Its
nonzero value implies the original chosen scalar is nonzero. -/
theorem actualIntrinsicAssignedChosenPriorNonzeroJan02(h:Assigned≠0):
    actualOldInheritedChosenProvenance432 odd
      (q.roles.map (actualOldLaterPhysicalRoleEntry432 DP SP mult Prior))
      (basisUnion q.firstMarks) (fromFirst q.firstMarks)
      (basisUnion q.firstBasis) (fromFirst q.firstBasis)≠0:=by
  intro h0
  apply h
  unfold actualIntrinsicPhysicalAssignedJan02 actualIntrinsicLocalAssignedReadJan02
    actualOldLaterProvenanceAssignedRead432 actualOldLaterProvenanceAssignedScalar432
  rw [h0]
  simp

/-- Every actual selected E copy retains its own hard product.
The coefficient may be zero for other reasons; the implication
uses only the genuine selected original inherited source. -/
theorem actualIntrinsicAssignedEHardNonzeroJan02
    (h:Assigned≠0)(c:Σe:E,Fin(mult (.inl e)))(hc0:.inl c∈q.roles):
    actualOldOccupiedHardProduct432 A χhard (R.Ehard c) z≠0:=by
  intro h0
  have hp:=actualIntrinsicAssignedChosenPriorNonzeroJan02 A D SLog mult Klocal guard
    t χhard χint margin P W0 q words z0 W agree ho hc odd out z h
  have hmem:(Prior).oldE c∈q.roles.map
      (actualOldLaterPhysicalRoleEntry432 DP SP mult Prior):=by
    exact List.mem_map.mpr ⟨.inl c,hc0,rfl⟩
  apply hp
  apply actualOldChosenProvenanceHasZeroRoleJan02 odd _ _ hmem
  intro J
  unfold actualOldOccupiedPhysicalGuardedPrior432 actualOldOccupiedGuardedPrior432
    actualOldOccupiedPhysicalGuard432
  rw [h0]
  exact actualOldOccupiedESelectedHardZeroJan02 _ _ _ _

theorem actualIntrinsicAssignedKHardNonzeroJan02
    (h:Assigned≠0)(k:K)(hk:.inr (.inr k)∈q.roles):
    actualOldOccupiedHardProduct432 A χhard (R.Khard k) z≠0:=by
  intro h0
  have hp:=actualIntrinsicAssignedChosenPriorNonzeroJan02 A D SLog mult Klocal guard
    t χhard χint margin P W0 q words z0 W agree ho hc odd out z h
  have hmem:(Prior).oldK k∈q.roles.map
      (actualOldLaterPhysicalRoleEntry432 DP SP mult Prior):=by
    exact List.mem_map.mpr ⟨.inr (.inr k),hk,rfl⟩
  apply hp
  apply actualOldChosenProvenanceHasZeroRoleJan02 odd _ _ hmem
  intro J
  unfold actualOldOccupiedPhysicalGuardedPrior432 actualOldOccupiedGuardedPrior432
    actualOldOccupiedPhysicalGuard432
  rw [h0]
  simp

end
end Step17Source.Occupied.Marked
