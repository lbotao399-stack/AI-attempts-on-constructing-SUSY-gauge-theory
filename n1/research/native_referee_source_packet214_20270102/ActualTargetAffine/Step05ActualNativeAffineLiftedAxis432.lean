import Step05ActualNativeLiftedDescriptorPeriodization432
import Step05ActualNativeFirstLiftedAffineMean432

/-! Actual lifted signed stored path integral of the local affine field.
The negative step reads the true predecessor. No global periodic affine potential. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq

def actualLiftedAffineRead432 (b:Fin 4→Fin 4→ℝ)(c:ℝ)
    (d:RawTopNativeLiftedDescriptor432):ℝ :=
  (if d.2 then 1 else -1)*firstLiftedAffine432 b c d.1.1 d.1.2

def actualLiftedAffineWord432 (b:Fin 4→Fin 4→ℝ)(c:ℝ)(x:LiftVector)(p:List Step):ℝ :=
  ((rawTopNativeLiftedPathDescriptors432 x p).map (actualLiftedAffineRead432 b c)).sum

theorem actualLiftedAffineShiftAxis432 (b:Fin 4→Fin 4→ℝ)(hdiag:∀j,b j j=0)
    (c:ℝ)(x:LiftVector)(i:Fin 4)(z:ℤ):
    firstLiftedAffine432 b c (fun j=>x j+if i=j then z else 0) i=
      firstLiftedAffine432 b c x i:=by
  unfold firstLiftedAffine432
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:i=j
  · subst j; simp [hdiag]
  · simp [h]

theorem actualLiftedAffineStepAxis432(b:Fin 4→Fin 4→ℝ)(hdiag:∀j,b j j=0)
    (c:ℝ)(x:LiftVector)(i:Fin 4)(s:Bool):
    firstLiftedAffine432 b c (rawTopNativeLiftedStepEnd432 x (if s then .inl i else .inr i)) i=
      firstLiftedAffine432 b c x i:=by
  cases s
  · convert actualLiftedAffineShiftAxis432 b hdiag c x i (-1) using 2
    funext j
    by_cases h:i=j <;> simp [rawTopNativeLiftedStepEnd432,signedNet,List.count_cons,beq_iff_eq,h]
  · convert actualLiftedAffineShiftAxis432 b hdiag c x i 1 using 2
    funext j
    by_cases h:i=j <;> simp [rawTopNativeLiftedStepEnd432,signedNet,List.count_cons,beq_iff_eq,h]

theorem actualLiftedAffineRepeatAxis432 (b:Fin 4→Fin 4→ℝ)(hdiag:∀j,b j j=0)
    (c:ℝ)(x:LiftVector)(i:Fin 4)(s:Bool)(k:ℕ):
    actualLiftedAffineWord432 b c x (List.replicate k (if s then .inl i else .inr i))=
      (if s then (k:ℝ) else -(k:ℝ))*firstLiftedAffine432 b c x i:=by
  induction k generalizing x with
  | zero => simp [actualLiftedAffineWord432,rawTopNativeLiftedPathDescriptors432]
  | succ k ih =>
    rw [List.replicate_succ]
    change actualLiftedAffineRead432 b c
        (rawTopNativeLiftedStepDescriptor432 x (if s then .inl i else .inr i)) +
        actualLiftedAffineWord432 b c
          (rawTopNativeLiftedStepEnd432 x (if s then .inl i else .inr i))
          (List.replicate k (if s then .inl i else .inr i)) = _
    rw [ih,actualLiftedAffineStepAxis432 b hdiag]
    cases s
    · have hs:firstLiftedAffine432 b c (rawTopNativeLiftedStepEnd432 x (.inr i)) i=
          firstLiftedAffine432 b c x i:=actualLiftedAffineStepAxis432 b hdiag c x i false
      simp [actualLiftedAffineRead432,rawTopNativeLiftedStepDescriptor432,hs]
      push_cast
      ring
    · simp [actualLiftedAffineRead432,rawTopNativeLiftedStepDescriptor432]
      push_cast
      ring

theorem actualLiftedAffineAxisRoute432(b:Fin 4→Fin 4→ℝ)(hdiag:∀j,b j j=0)
    (c:ℝ)(x:LiftVector)(i:Fin 4)(z:ℤ):
    actualLiftedAffineWord432 b c x (axisRoute i z)=(z:ℝ)*firstLiftedAffine432 b c x i:=by
  by_cases h:z<0
  · have he:axisRoute i z=List.replicate z.natAbs (if false then Sum.inl i else Sum.inr i):=by
      simp [axisRoute,h]
    rw [he,actualLiftedAffineRepeatAxis432 b hdiag]
    simp only [Bool.false_eq_true,if_false]
    congr 1
    exact_mod_cast (show -(z.natAbs:ℤ)=z by omega)
  · have he:axisRoute i z=List.replicate z.natAbs (if true then Sum.inl i else Sum.inr i):=by
      simp [axisRoute,h]
    rw [he,actualLiftedAffineRepeatAxis432 b hdiag]
    simp only [if_true]
    congr 1
    have hz:(z.natAbs:ℤ)=z:=Int.natAbs_of_nonneg (le_of_not_gt h)
    exact (Int.cast_natCast (R:=ℝ) z.natAbs).symm.trans (congrArg (fun a:ℤ=>(a:ℝ)) hz)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualLiftedAffineAxisRoute432
