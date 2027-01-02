import Step05ActualNativeJointAllCellShell432
import Step05ActualNativeP2RowCellEquiv432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {N M:ℕ+}
local instance allCellN:NeZero N.val:=⟨N.ne_zero⟩
local instance allCellM:NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
abbrev RawTopNativeAllCellLabel432(L:ℕ):Type:=(RawTopBlochSlot432 L×Fin 3)⊕(Fin 4×Fin 3)
def rawTopNativeSumCellEquiv432{A B X C D:Type}(E:A≃X×C)(F:B≃X×D):(A⊕B)≃X×(C⊕D) where
  toFun
    | .inl a=>((E a).1,.inl (E a).2)
    | .inr b=>((F b).1,.inr (F b).2)
  invFun
    | (x,.inl c)=>.inl (E.symm (x,c))
    | (x,.inr d)=>.inr (F.symm (x,d))
  left_inv p:=by cases p <;> simp
  right_inv p:=by rcases p with ⟨x,c|d⟩ <;> simp

def rawTopNativeCoarseStrikeCellEquiv432:Link M.val×Fin 3≃NativeSite M.val×(Fin 4×Fin 3) where
  toFun q:=(toNativeSite q.1.1,q.1.2,q.2)
  invFun q:=(((actualOldNativeSiteEquiv432 M).symm q.1,q.2.1),q.2.2)
  left_inv p:=by
    rcases p with ⟨⟨x,j⟩,c⟩
    change (((actualOldNativeSiteEquiv432 M).symm ((actualOldNativeSiteEquiv432 M) x),j),c)=_
    rw [Equiv.symm_apply_apply]
  right_inv p:=by
    rcases p with ⟨x,j,c⟩
    change (((actualOldNativeSiteEquiv432 M) ((actualOldNativeSiteEquiv432 M).symm x)),j,c)=_
    rw [Equiv.apply_symm_apply]

def rawTopNativePhysicalAllCellEquiv432:RawTopNativeJointAllSlot432 N M≃NativeSite M.val×RawTopNativeAllCellLabel432 step.L:=
  (Equiv.sumAssoc (Link N.val×Fin 3) (Site M.val×Fin 3) (Link M.val×Fin 3)).symm.trans
    (rawTopNativeSumCellEquiv432 (rawTopNativeJointCellEquiv432 (hNM:=hNM)) (rawTopNativeCoarseStrikeCellEquiv432 (M:=M)))

theorem rawTopNativePhysicalAllCellAnchor432(q:RawTopNativeJointAllSlot432 N M):
    rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L q=(rawTopNativePhysicalAllCellEquiv432 (hNM:=hNM) q).1:=by
  rcases q with q|q
  · exact rawTopNativeJointCellAnchor432 (hNM:=hNM) (.inl q)
  · rcases q with q|q
    · exact rawTopNativeJointCellAnchor432 (hNM:=hNM) (.inr q)
    · rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSumCellEquiv432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseStrikeCellEquiv432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalAllCellAnchor432
