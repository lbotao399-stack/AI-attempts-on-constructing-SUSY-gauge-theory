import ActualOldRatioCanonicalProvenanceSum432
import ActualOldLaterSelectedProvenanceDirectRead432

/-! Direct actual old one-component signed provenance receiver.
The extra current ratio role has no external or old basis legs,
and each longer conditional term keeps its genuine actual
branch-selected Prior T'. Numerical covariance is only for the
complete same observer after canonical unit insertion and
actual geometric admitted/read equality. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{G E K Optional Mark Chart:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role"=>ActualOldComponentInheritedRole432 D SLog mult
local notation "Prior"=>ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=Optional)(K:=K)
    (Mark:=Mark)(mult:=fun e=>mult (.inl e))
variable (roles roles':List Role)(k:ℕ)(hk:k≤roles.length)(hlen:roles'.length=roles.length+1)
variable (W0:ActualOldResolvedWick432 N M Read)(W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Out"=>SignedSlot (Slot M.val)
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))
local notation "Assign" A C=>ActualOldLaterInheritedWickAssignment432 W0 A C
variable (T T':∀j:Fin Lw.count,∀A C:Basis,Assign A C→List(Basis×Basis)→Chart→Prior)
variable (allowed allowed':ActualOldLaterSelectedAssignmentMask432 (Mark:=Mark) W0 Lw)
variable (pAllowed pAllowed':Finset Mark→List(Finset Mark×Finset Mark)→
    ∀j:Fin Lw.count,∀A C:Basis,Assign A C→List(Basis×Basis)→Bool)
variable (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
variable (I:Finset Mark)(cs:List(Finset Mark×Finset Mark))(hcs:cs.length=roles.length)
variable (out:Finset Out)(z:Chart)
local notation "cs'"=>actualOldRatioInsertUnitExternal432 k I cs
local notation "ins" A=>actualOldRatioInsertUnitBasis432 k A
local notation "bank" j A C d bs=>
    roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs z))
local notation "bank'" j A C d bs=>
    roles'.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (T' j A C d bs z))
/-- Exact registered canonical branch: the new bank is the
original chosen prior on all true nonratio roles, with one
literal unit inserted. Rare E guards are still inside each
actual per-assignment prior. -/
variable (hBank:∀j A C d bs,bs∈actualOldInheritedProvenanceRoster432 (N:=N) roles.length→
    bank' j A C d (ins A bs)=actualOldRatioInsertUnitRole432 k (bank j A C d bs))
/-- The true inserted role is unit even on incompatible longer
branches. No equality of their other prior roles is needed. -/
variable (hUnit:∀j A C d bs,∃w:List(Finset Mark→OldInheritedExt432 N.val),
    w.length=roles.length∧bank' j A C d bs=actualOldRatioInsertUnitRole432 k w)
/-- Actual structural fixed whole-site and selected physical
branch admission transported only on the canonical image. -/
variable (hMask:∀j A C d bs,bs∈actualOldInheritedProvenanceRoster432 (N:=N) roles.length→
    (allowed I cs j A C d && pAllowed I cs j A C d bs)=
      (allowed' I cs' j A C d && pAllowed' I cs' j A C d (ins A bs)))

theorem actualOldRatioLaterSelectedDirectReadRegroup432:
    actualOldLaterSelectedProvenanceDirectRead432 D SLog mult roles' W0 W agree ho hc Lw
      allowed' T' pAllowed' odd h divisor V I cs' out z=
      actualOldLaterSelectedProvenanceDirectRead432 D SLog mult roles W0 W agree ho hc Lw
      allowed T pAllowed odd h divisor V I cs out z:=by
  classical
  unfold actualOldLaterSelectedProvenanceDirectRead432
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro A _
  apply Finset.sum_congr rfl;intro C _
  apply Finset.sum_congr rfl;intro d _
  rw [hlen]
  apply actualOldRatioCanonicalProvenanceSum432 roles.length k A hk
  · intro bs hbs
    rw [←hMask j A C d bs hbs]
    congr 1
    unfold actualOldLaterProvenanceAssignedRead432 actualOldLaterProvenanceAssignedScalar432
    rw [hBank j A C d bs hbs]
    have hlen0:(bank j A C d bs).length=roles.length:=by simp
    have hbs0:bs.length=roles.length:=(actualOldRatioProvenanceRosterMem432 roles.length bs).mp hbs
    rw [actualOldRatioOptionalUnitInsertProvenance432 odd _ k (hlen0.symm ▸ hk)
      I cs (hcs.trans hlen0.symm) A bs (hbs0.trans hlen0.symm)]
  · intro bs hbs hOutside
    obtain ⟨w,hw,he⟩:=hUnit j A C d bs
    have hb:bs.length=roles.length+1:=
      (actualOldRatioProvenanceRosterMem432 (roles.length+1) bs).mp hbs
    have hzero:=actualOldRatioUnitProvenanceOutsideZero432 odd w k (hw.symm ▸ hk)
      I cs (hcs.trans hw.symm) A bs (hb.trans (congrArg (·+1) hw).symm) hOutside
    unfold actualOldLaterProvenanceAssignedRead432 actualOldLaterProvenanceAssignedScalar432
    rw [he,hzero]
    simp

end
end Step17Source.Occupied.Marked
