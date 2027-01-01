import ActualOldNativeAllChannelAnchorShell432
import ActualOldNativeAffineSignedCenteredParent432
/-! Literal original row/column anchor registration of the ordered
physical jet source. The fine row signed coarse parent commutes by
the exact actual odd-L centered-parent theorem, not by a new
unregistered anchor. Noise uses original signed root before edge
predecessor, physical column the original stored fine root. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualSixPhysicalRows851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432

theorem actualOldNativeOrderedFineRowAnchor432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)(h:H)(f:RegisteredFace N.val)(i:Fin 2)(c:Fin 3):
    actualOldNativeAllChannelRowAnchor432 N M step.L (h,.inl (f,i,c))=
      toNativeSite (actualOldNativeAffineSignedSite432 h (physicalParent (m:=M.val) step.L f.1)):=by
  change nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1)=_
  have hx:toNativeSite (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1))=
      nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1):=by
    funext j;exact fromNativeSiteCoord _ j
  rw [←hx,actualOldNativeAffineSignedCenteredParent432 step.L hOdd step.hL hNM]

theorem actualOldNativeOrderedNoiseRowAnchor432(step:ActualOrdinaryHistoryStep)(h:H)
    (e:RegisteredBond M.val)(c:Fin 3):
    actualOldNativeAllChannelRowAnchor432 N M step.L (h,.inr (e,c))=
      toNativeSite (actualOldNativeAffineSignedSite432 h e.1):=rfl

theorem actualOldNativeOrderedPhysicalColumnAnchor432(step:ActualOrdinaryHistoryStep)
    (q:ActualOldDirectCol432 N):
    actualOldNativePhysicalColumnAnchor432 N M step.L q=
      toNativeSite (physicalParent (m:=M.val) step.L q.1.1):=by
  change nativeCenteredParent (m:=M.val) step.L q.1.1=_
  symm
  funext j;exact fromNativeSiteCoord _ j
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedFineRowAnchor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedNoiseRowAnchor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedPhysicalColumnAnchor432
