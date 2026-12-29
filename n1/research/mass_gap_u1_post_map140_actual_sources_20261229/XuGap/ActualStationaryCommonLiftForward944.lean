import XuGap.ActualStationaryFundamentalForwardChart944
import XuGap.ActualStationaryFixedPeriodPathChart948

/-! One literal rooted integer lift of a short connected physical
query patch induces both finite-period location maps. Each actual
path step uses its signed displacement, not a separate target
geometry. Physical fundamental link matching remains explicit. -/
namespace XuGap.ActualStationaryCommonLiftForward944
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config SU2)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add)
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryFundamentalForwardChart944
open XuGap.ActualStationaryFixedPeriodShortChart948
noncomputable section
variable {n m:ℕ} [NeZero n] [NeZero m] {X:Type}

def liftedSite (root:FlatSite n) (p:X→Index) (x:X):FlatSite n:=torusShift n root (p x)

omit [NeZero n] in
theorem liftedSite_step (root:FlatSite n) (p:X→Index) (x y:X) (s:Step)
    (hp:p y=p x+stepVector s):
    liftedSite root p y=torusShift n (liftedSite root p x) (stepVector s):=by
  unfold liftedSite
  rw [hp,torusShift_add]

def alignedCover (next:X→Step→X) (p:X→Index) (r:FlatSite n) (q:FlatSite m)
    (A:Config n) (B:Config m) (g:X→SU2):X→List Step→Prop
 | _,[]=>True
 | x,s::l=>
    p (next x s)=p x+stepVector s ∧
    (A (forwardQuery (liftedSite r p x) s)=
      if (turnStep s).2 then g x*B (forwardQuery (liftedSite q p x) s)*(g (next x s))⁻¹
      else g (next x s)*B (forwardQuery (liftedSite q p x) s)*(g x)⁻¹) ∧
    alignedCover next p r q A B g (next x s) l

theorem alignedCover_forward (next:X→Step→X) (p:X→Index) (r:FlatSite n) (q:FlatSite m)
    (A:Config n) (B:Config m) (g:X→SU2) (x:X) (l:List Step)
    (hc:alignedCover next p r q A B g x l):
    alignedForward next (liftedSite r p) (liftedSite q p) A B g x l:=by
  induction l generalizing x with
  | nil=>trivial
  | cons s l ih=>
    obtain ⟨hp,hread,ht⟩:=hc
    exact ⟨liftedSite_step r p x (next x s) s hp,
      liftedSite_step q p x (next x s) s hp,hread,ih _ ht⟩

omit [NeZero n] [NeZero m] in
theorem actualShortChart_liftedStep (r:FlatSite n) (q:FlatSite m) (v:X→FlatSite n) (D E:ℝ)
    (T:RootedShortChart r v D) (hshort:2*D+E<(n:ℝ))
    (x y:X) (s:Step) (hs:torusShift n (v x) (stepVector s)=v y)
    (hbound:indexLength (stepVector s)≤E):
    liftedSite q T.p y=torusShift m (liftedSite q T.p x) (stepVector s):=by
  exact liftedSite_step q T.p x y s (T.edge_lift hshort x y (stepVector s) hs hbound).symm

end
end XuGap.ActualStationaryCommonLiftForward944
#print axioms XuGap.ActualStationaryCommonLiftForward944.liftedSite_step
#print axioms XuGap.ActualStationaryCommonLiftForward944.alignedCover_forward
#print axioms XuGap.ActualStationaryCommonLiftForward944.actualShortChart_liftedStep
