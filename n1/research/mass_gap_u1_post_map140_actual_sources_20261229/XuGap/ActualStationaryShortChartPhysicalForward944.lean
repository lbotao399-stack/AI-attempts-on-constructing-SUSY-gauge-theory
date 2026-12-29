import XuGap.ActualStationaryCommonLiftForward944

/-! Import actual physical rooted short source chart and its original
edge incidence. The target coordinates and endpoint shifts follow
from unique short lifted labels. Only exact matched fundamental link
values remain as the physical common-chart assumption. -/
namespace XuGap.ActualStationaryShortChartPhysicalForward944
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config SU2)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryFundamentalForwardChart944
open XuGap.ActualStationaryCommonLiftForward944
open XuGap.ActualStationaryFixedPeriodShortChart948
noncomputable section
variable {n m:ℕ} [NeZero n] [NeZero m] {X:Type}

def physicalShortForward (next:X→Step→X) (r:FlatSite n) (q:FlatSite m)
    (v:X→FlatSite n) {D:ℝ} (T:RootedShortChart r v D) (E:ℝ)
    (A:Config n) (B:Config m) (g:X→SU2):X→List Step→Prop
 | _,[]=>True
 | x,s::l=>
    torusShift n (v x) (stepVector s)=v (next x s) ∧
    indexLength (stepVector s)≤E ∧
    (A (forwardQuery (v x) s)=
      if (turnStep s).2 then g x*B (forwardQuery (liftedSite q T.p x) s)*(g (next x s))⁻¹
      else g (next x s)*B (forwardQuery (liftedSite q T.p x) s)*(g x)⁻¹) ∧
    physicalShortForward next r q v T E A B g (next x s) l

theorem physicalShortForward_cover (next:X→Step→X) (r:FlatSite n) (q:FlatSite m)
    (v:X→FlatSite n) {D E:ℝ} (T:RootedShortChart r v D) (hshort:2*D+E<(n:ℝ))
    (A:Config n) (B:Config m) (g:X→SU2) (x:X) (l:List Step)
    (hc:physicalShortForward next r q v T E A B g x l):
    alignedCover next T.p r q A B g x l:=by
  induction l generalizing x with
  | nil=>trivial
  | cons s l ih=>
    obtain ⟨hedge,hlen,hread,ht⟩:=hc
    refine ⟨(T.edge_lift hshort x (next x s) (stepVector s) hedge hlen).symm,?_,ih _ ht⟩
    simpa only [liftedSite,T.endpoint] using hread

theorem physicalShortForward_aligned (next:X→Step→X) (r:FlatSite n) (q:FlatSite m)
    (v:X→FlatSite n) {D E:ℝ} (T:RootedShortChart r v D) (hshort:2*D+E<(n:ℝ))
    (A:Config n) (B:Config m) (g:X→SU2) (x:X) (l:List Step)
    (hc:physicalShortForward next r q v T E A B g x l):
    alignedForward next v (liftedSite q T.p) A B g x l:=by
  have hv:liftedSite r T.p=v:=funext T.endpoint
  have h:=alignedCover_forward next T.p r q A B g x l
    (physicalShortForward_cover next r q v T hshort A B g x l hc)
  rwa [hv] at h

end
end XuGap.ActualStationaryShortChartPhysicalForward944
#print axioms XuGap.ActualStationaryShortChartPhysicalForward944.physicalShortForward_cover
#print axioms XuGap.ActualStationaryShortChartPhysicalForward944.physicalShortForward_aligned
