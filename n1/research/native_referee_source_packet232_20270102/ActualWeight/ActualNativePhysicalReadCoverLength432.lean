import ActualNativePhysicalLiftLen432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix
noncomputable section
set_option quotPrecheck false
variable {m:ℕ}[NeZero m]{I J Read:Type}
variable {A:ActualCountableColorPath I J Read}{f:I→NativeSite m}{g:J→NativeSite m}
  {s:Read→NativeSite m}{a:ℝ}
theorem actualNativePhysicalReadCover432(u:ActualNativePhysicalPathReach432 A f g s a)
    (i:I)(j:J)(p:A.Path i j)(hp:A.coeff i j p≠0)(D:ℕ)(hD:4*u.len i j p≤D):
    ∀e∈A.reads i j p,∃d:LiftVector,(∀k,f i k+(d k:ZMod m)=s e k)∧∀k,|d k|≤(D:ℤ):=by
  intro e he
  have h:nativeSupDist (f i) (s e)≤D:=(u.left i j p hp e he).trans hD
  obtain ⟨d,hd,hdb⟩:=nativeSupSpec (f i) (s e)
  exact ⟨d,fun k=>congrFun hd k,fun k=>(hdb k).trans (by exact_mod_cast h)⟩
theorem actualNativePhysicalCanonicalLengthOfWeight432(u:ActualNativePhysicalPathReach432 A f g s a)
    (ha:0<a)(i:I)(j:J)(p:A.Path i j)
    (h:Real.exp (a*((canonicalRoute (A.lift i j p)).length:ℝ))≤A.weight i j p):
    (canonicalRoute (A.lift i j p)).length≤u.len i j p:=by
  rw [u.weight] at h
  have h' := le_of_mul_le_mul_left (Real.exp_le_exp.mp h) ha
  exact_mod_cast h'
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalReadCover432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalCanonicalLengthOfWeight432
