import ActualIntrinsicLocalAssignedNumericJan02

/-! Direct original post-Wick role nonzero detector on the
actual selected local ordered exterior product. Canonical
protected D/SL raw hard zero yields zero of its own original
coefficient; this receiver proves zero of the entire actual
assigned read independently of graph signs, Wick terms and
the first divisor. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualExteriorCoefficientRead851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{E K Optional Mark Chart:Type}
  [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional]
  [Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS"=>Slot M.val
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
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
local notation "PostRole"=>ActualOldSelectedPostRole432 D SLog
variable (W0:ActualOldResolvedWick432 N M Read)
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))
variable (q:ActualIntrinsicLocalAssignedTraceJan02 (K:=K) (Optional:=Optional) (Mark:=Mark) D SLog mult W0)
variable (words:List (ActualOldPricedNumberedWord432 (Slot N.val) Read Chart))(z0:Chart)
variable (W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
variable (prior:Chart→Prior)
variable (odd:Mark→Bool)(out:Finset Out)(z:Chart)

theorem actualIntrinsicLocalPostRoleZeroJan02(u:PostRole)(hu:u∈q.post)
    (hz:actualOldSelectedPostRoleValue432 D SLog 1 z u=0):
    actualIntrinsicLocalPostJan02 D SLog mult W0 q z=0:=by
  unfold actualIntrinsicLocalPostJan02
  apply List.prod_eq_zero
  exact List.mem_map.mpr ⟨u,hu,hz⟩

theorem actualIntrinsicLocalAssignedPostZeroJan02
    (hz:actualIntrinsicLocalPostJan02 D SLog mult W0 q z=0):
    actualIntrinsicLocalAssignedReadJan02 D SLog mult W0 q words z0 W agree ho hc
      prior odd out z=0:=by
  unfold actualIntrinsicLocalAssignedReadJan02 actualOldLaterProvenanceAssignedRead432
  rw [hz]
  simp

theorem actualIntrinsicLocalAssignedGraphRoleNonzeroJan02
    (h:actualIntrinsicLocalAssignedReadJan02 D SLog mult W0 q words z0 W agree ho hc
      prior odd out z≠0)
    (u:ActualPostGraphKey DP)(hu:some (.inl u)∈q.post):
    (D.at z).coef u.1 u.2.1 u.2.2≠0:=by
  intro hz
  apply h
  apply actualIntrinsicLocalAssignedPostZeroJan02
  apply actualIntrinsicLocalPostRoleZeroJan02 D SLog mult W0 q z (some (.inl u)) hu
  simp [actualOldSelectedPostRoleValue432,actualPostGraphWeightedOccurrence,hz]

theorem actualIntrinsicLocalAssignedScalarRoleNonzeroJan02
    (h:actualIntrinsicLocalAssignedReadJan02 D SLog mult W0 q words z0 W agree ho hc
      prior odd out z≠0)
    (u:ActualClosedScalarKey SP)(hu:some (.inr u)∈q.post):
    (SLog.at z).coef u.1 u.1 u.2≠0:=by
  intro hz
  apply h
  apply actualIntrinsicLocalAssignedPostZeroJan02
  apply actualIntrinsicLocalPostRoleZeroJan02 D SLog mult W0 q z (some (.inr u)) hu
  simp [actualOldSelectedPostRoleValue432,actualClosedScalarOccurrence,hz]

end
end Step17Source.Occupied.Marked
