import XuGap.ActualStationaryFundamentalLocalChart944

/-! Complete fundamental forward-link chart guard for each signed
step. The negative orientation reads the true retreat edge, with
source and target gauges reversed before taking the inverse. -/
namespace XuGap.ActualStationaryFundamentalForwardChart944
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config SU2)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryFundamentalPath944
open XuGap.ActualStationaryFundamentalLocalChart944
noncomputable section
variable {n m:ℕ} [NeZero n] [NeZero m] {X:Type}

theorem fundamentalStep_from_forward (A:Config n) (B:Config m)
    (x:FlatSite n) (y:FlatSite m) (s:Step) (a b:SU2)
    (hf:A (forwardQuery x s)=
      if (turnStep s).2 then a*B (forwardQuery y s)*b⁻¹
      else b*B (forwardQuery y s)*a⁻¹):
    fundamentalStep A x s=a*fundamentalStep B y s*b⁻¹:=by
  unfold fundamentalStep carry
  by_cases hs:(turnStep s).2=true
  · simp only [hs,if_true] at hf ⊢
    simpa only [forwardQuery,hs,if_true] using hf
  · have hfalse:(turnStep s).2=false:=Bool.eq_false_of_not_eq_true hs
    simp only [hfalse,Bool.false_eq_true,if_false] at hf ⊢
    have hh:A (retreat ((neutralSite n).symm x) (turnStep s).1,(turnStep s).1)=
      b*B (retreat ((neutralSite m).symm y) (turnStep s).1,(turnStep s).1)*a⁻¹:=by
      simpa only [forwardQuery,hfalse,Bool.false_eq_true,if_false] using hf
    rw [hh]
    group

def alignedForward (next:X→Step→X) (f:X→FlatSite n) (h:X→FlatSite m)
    (A:Config n) (B:Config m) (g:X→SU2): X→List Step→Prop
 | _,[]=>True
 | x,s::l=>
    f (next x s)=torusShift n (f x) (stepVector s) ∧
    h (next x s)=torusShift m (h x) (stepVector s) ∧
    (A (forwardQuery (f x) s)=
      if (turnStep s).2 then g x*B (forwardQuery (h x) s)*(g (next x s))⁻¹
      else g (next x s)*B (forwardQuery (h x) s)*(g x)⁻¹) ∧
    alignedForward next f h A B g (next x s) l

theorem alignedForward_local (next:X→Step→X) (f:X→FlatSite n) (h:X→FlatSite m)
    (A:Config n) (B:Config m) (g:X→SU2) (x:X) (l:List Step)
    (hc:alignedForward next f h A B g x l):
    alignedLocal next f h A B g x l:=by
  induction l generalizing x with
  | nil=>trivial
  | cons s l ih=>
    obtain ⟨hf,hh,hstep,ht⟩:=hc
    exact ⟨hf,hh,fundamentalStep_from_forward A B (f x) (h x) s _ _ hstep,ih _ ht⟩

theorem fundamental_path_forward_chart (next:X→Step→X) (f:X→FlatSite n) (h:X→FlatSite m)
    (A:Config n) (B:Config m) (g:X→SU2) (x:X) (l:List Step)
    (hc:alignedForward next f h A B g x l):
    fundamentalPath A (f x) l=g x*fundamentalPath B (h x) l*(g (pathEnd next x l))⁻¹:=
  fundamental_path_chart next f h A B g x l (alignedForward_local next f h A B g x l hc)

end
end XuGap.ActualStationaryFundamentalForwardChart944
#print axioms XuGap.ActualStationaryFundamentalForwardChart944.fundamentalStep_from_forward
#print axioms XuGap.ActualStationaryFundamentalForwardChart944.alignedForward_local
#print axioms XuGap.ActualStationaryFundamentalForwardChart944.fundamental_path_forward_chart
