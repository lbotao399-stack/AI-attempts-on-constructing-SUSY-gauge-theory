import ActualNativePhysicalPathReach432
import ActualOldNativeBandLiftLength432
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {m:ℕ}[NeZero m]{I J K Read:Type}
def ActualNativePhysicalLiftLen432{A:ActualCountableColorPath I J Read}
    {f:I→NativeSite m}{g:J→NativeSite m}{s:Read→NativeSite m}{a:ℝ}
    (u:ActualNativePhysicalPathReach432 A f g s a):Prop:=
    ∀i j p,A.coeff i j p≠0→actualOldNativeBandLiftLength432 (A.lift i j p)≤u.len i j p
namespace ActualNativePhysicalLiftLen432
variable {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
  {f:I→NativeSite m}{g:J→NativeSite m}{h:K→NativeSite m}{s:Read→NativeSite m}{a:ℝ}
  {u:ActualNativePhysicalPathReach432 A f g s a}{v:ActualNativePhysicalPathReach432 B g h s a}
theorem mul (hu:ActualNativePhysicalLiftLen432 u)(hv:ActualNativePhysicalLiftLen432 v):
    ActualNativePhysicalLiftLen432 (u.mul v):=by
  intro i k p hp
  have hA:A.coeff i p.1 p.2.1≠0:=fun he=>hp (by change A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2=0;rw [he,zero_mul])
  have hB:B.coeff p.1 k p.2.2≠0:=fun he=>hp (by change A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2=0;rw [he,mul_zero])
  calc
    _≤actualOldNativeBandLiftLength432 (A.lift i p.1 p.2.1)+actualOldNativeBandLiftLength432 (B.lift p.1 k p.2.2):=by
      unfold actualOldNativeBandLiftLength432
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j _=>Int.natAbs_add_le _ _)
    _≤_:=add_le_add (hu i p.1 p.2.1 hA) (hv p.1 k p.2.2 hB)
theorem add{B:ActualCountableColorPath I J Read}{v:ActualNativePhysicalPathReach432 B f g s a}
    (hu:ActualNativePhysicalLiftLen432 u)(hv:ActualNativePhysicalLiftLen432 v):
    ActualNativePhysicalLiftLen432 (u.add v):=by
  intro i j p hp
  cases p with
  | inl p=>exact hu i j p hp
  | inr p=>exact hv i j p hp
theorem scale (hu:ActualNativePhysicalLiftLen432 u)(z:ℂ):
    ActualNativePhysicalLiftLen432 (u.scale z):=by
  intro i j p hp
  exact hu i j p (fun he=>hp (by change z•A.coeff i j p=0;rw [he,smul_zero]))
theorem adj (hu:ActualNativePhysicalLiftLen432 u):
    ActualNativePhysicalLiftLen432 u.adj:=by
  intro j i p hp
  have hA:A.coeff i j p≠0:=fun he=>hp (by change (A.coeff i j p)ᴴ=0;rw [he,Matrix.conjTranspose_zero])
  have hh:=hu i j p hA
  change actualOldNativeBandLiftLength432 (-(A.lift i j p))≤u.len i j p
  unfold actualOldNativeBandLiftLength432 at hh ⊢
  simpa only [Pi.neg_apply,Int.natAbs_neg] using hh
theorem one [DecidableEq I](f:I→NativeSite m)(s:Read→NativeSite m)(a:ℝ):
    ActualNativePhysicalLiftLen432 (ActualNativePhysicalPathReach432.one f s a):=by
  intro i j p hp
  simp [ActualCountableColorPath.one,actualOldNativeBandLiftLength432,ActualNativePhysicalPathReach432.one]
theorem pow [DecidableEq I]{A:ActualCountableColorPath I I Read}{u:ActualNativePhysicalPathReach432 A f f s a}
    (hu:ActualNativePhysicalLiftLen432 u):∀k,ActualNativePhysicalLiftLen432 (u.pow k)
  | 0=>one f s a
  | k+1=>hu.mul (pow hu k)
theorem series(c:ℕ→ℂ){A:ℕ→ActualCountableColorPath I J Read}
    {u:∀k,ActualNativePhysicalPathReach432 (A k) f g s a}
    (hu:∀k,ActualNativePhysicalLiftLen432 (u k)):
    ActualNativePhysicalLiftLen432 (ActualNativePhysicalPathReach432.series c u):=by
  intro i j p hp
  exact ((hu p.1).scale (c p.1)) i j p.2 hp
end ActualNativePhysicalLiftLen432
theorem actualNativePhysicalCanonicalLengthLe432{A:ActualCountableColorPath I J Read}
    {f:I→NativeSite m}{g:J→NativeSite m}{s:Read→NativeSite m}{a:ℝ}
    {u:ActualNativePhysicalPathReach432 A f g s a}(hu:ActualNativePhysicalLiftLen432 u)
    (i:I)(j:J)(p:A.Path i j)(hp:A.coeff i j p≠0):
    (canonicalRoute (A.lift i j p)).length≤u.len i j p:=by
  rw [canonicalRoute_length]
  exact hu i j p hp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalLiftLen432.mul
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalCanonicalLengthLe432
