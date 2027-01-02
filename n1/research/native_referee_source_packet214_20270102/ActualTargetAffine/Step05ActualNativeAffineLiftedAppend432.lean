import Step05ActualNativeAffineLiftedAxis432

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq

theorem actualLiftedAffineWordAppend432 (b:Fin 4→Fin 4→ℝ)(c:ℝ)
    (x:LiftVector)(p q:List Step):
    actualLiftedAffineWord432 b c x (p++q)=actualLiftedAffineWord432 b c x p+
      actualLiftedAffineWord432 b c (fun j=>x j+signedNet p j) q:=by
  induction p generalizing x with
  | nil=>simp [actualLiftedAffineWord432,rawTopNativeLiftedPathDescriptors432,signedNet]
  | cons s p ih=>
    change actualLiftedAffineRead432 b c (rawTopNativeLiftedStepDescriptor432 x s)+
      actualLiftedAffineWord432 b c (rawTopNativeLiftedStepEnd432 x s) (p++q)=
      (actualLiftedAffineRead432 b c (rawTopNativeLiftedStepDescriptor432 x s)+
        actualLiftedAffineWord432 b c (rawTopNativeLiftedStepEnd432 x s) p)+
        actualLiftedAffineWord432 b c (fun j=>x j+signedNet (s::p) j) q
    rw [ih,add_assoc]
    congr 2
    apply congrArg (fun y:LiftVector=>actualLiftedAffineWord432 b c y q)
    funext j
    have h:=signedNet_append [s] p j
    change signedNet (s::p) j=signedNet [s] j+signedNet p j at h
    simp [rawTopNativeLiftedStepEnd432,h,add_assoc]

theorem actualLiftedAffineShift432 (b:Fin 4→Fin 4→ℝ)(c:ℝ)(x:LiftVector)
    (i j:Fin 4)(z:ℤ):
    firstLiftedAffine432 b c (fun k=>x k+if j=k then z else 0) i=
      firstLiftedAffine432 b c x i+(c/2)*(z:ℝ)*b j i:=by
  unfold firstLiftedAffine432
  push_cast
  simp only [add_mul,Finset.sum_add_distrib,mul_add]
  -- The singleton displacement is the actual ordered-axis contribution.
  have he:(∑k:Fin 4,(if j=k then (z:ℝ) else 0)*b k i)=(z:ℝ)*b j i:=by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk;simp [Ne.symm hk]
    · simp
  rw [he]
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualLiftedAffineWordAppend432
#print axioms Step17Source.Occupied.Marked.actualLiftedAffineShift432
