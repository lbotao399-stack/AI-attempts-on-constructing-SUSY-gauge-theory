import ActualOldNativeFiveAffineRadial432
import ActualOldNativeInjectiveLocalLiftRebound432
/-! Genuine physical lifted finite box for literal Five affine test.
No replacement under periodic wrap: bounded integer lifts inject,
and actual positive native advances read their adjacent lift. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : BEq Step := instBEqOfDecidableEq
def fiveLiftSite432(x:Site n)(z:LiftVector):Site n:=endSigned x (canonicalRoute z)
def fiveLiftBound432(P:ℕ)(z:LiftVector):Prop:=∀j,|z j|≤(P:ℤ)
def fiveLiftReal432(z:LiftVector):FiveLiftPos432:=fun j=>(z j:ℝ)
def fiveLiftIntegerStep432(k:Fin 4):LiftVector:=fun j=>if j=k then 1 else 0
theorem fiveLiftSiteInjective432(x:Site n)(P:ℕ)(hn:2*P<n)
    (z w:LiftVector)(hz:fiveLiftBound432 P z)(hw:fiveLiftBound432 P w)
    (he:fiveLiftSite432 x z=fiveLiftSite432 x w):z=w:=by
  funext j
  have h:=congrArg (fun y=>actualOldNativeCoord432 y j) he
  unfold fiveLiftSite432 at h
  rw [actualOldNativeCoordEndSigned432,actualOldNativeCoordEndSigned432,canonicalRoute_net,canonicalRoute_net] at h
  have hcast:=add_left_cancel h
  apply actualOldNativeIntCastInjectiveSmall432 (n:=n) _ _ hcast
  have h1:=abs_le.mp (hz j)
  have h2:=abs_le.mp (hw j)
  rw [abs_lt]
  constructor <;> omega
theorem fiveLiftSiteAdvance432(x:Site n)(z:LiftVector)(j:Fin 4):
    fiveLiftSite432 x (z+fiveLiftIntegerStep432 j)=advance (fiveLiftSite432 x z) j:=by
  unfold fiveLiftSite432
  apply actualOldNativeCanonicalEndEq432
  intro k
  rw [actualOldNativeCoordAdvance432,actualOldNativeCoordEndSigned432,canonicalRoute_net]
  by_cases h:j=k
  · subst k; simp [fiveLiftIntegerStep432,Pi.add_apply,Int.cast_add,add_assoc]
  · simp [fiveLiftIntegerStep432,Pi.add_apply,h,Ne.symm h]
def fiveLiftPhysicalPotential432(x:Site n)(P:ℕ)(B:FiveConstantCurv432)(T:FiveAffineCurv432)
    (e:Link n):ℝ:=by
  classical
  exact if h:∃z:LiftVector,fiveLiftBound432 P z∧fiveLiftSite432 x z=e.1 then
      actualFiveAffineRadialEdge432 B T (fiveLiftReal432 (Classical.choose h)) e.2 else 0
theorem fiveLiftPhysicalPotentialRead432(x:Site n)(P:ℕ)(hn:2*P<n)
    (B:FiveConstantCurv432)(T:FiveAffineCurv432)(z:LiftVector)(hz:fiveLiftBound432 P z)(j:Fin 4):
    fiveLiftPhysicalPotential432 x P B T (fiveLiftSite432 x z,j)=
      actualFiveAffineRadialEdge432 B T (fiveLiftReal432 z) j:=by
  classical
  unfold fiveLiftPhysicalPotential432
  let h:∃w:LiftVector,fiveLiftBound432 P w∧fiveLiftSite432 x w=fiveLiftSite432 x z:=⟨z,hz,rfl⟩
  rw [dif_pos h]
  have hs:=Classical.choose_spec h
  rw [fiveLiftSiteInjective432 x P hn _ z hs.1 hz hs.2]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.fiveLiftSiteInjective432
#print axioms Step17Source.Occupied.Marked.fiveLiftSiteAdvance432
#print axioms Step17Source.Occupied.Marked.fiveLiftPhysicalPotentialRead432
