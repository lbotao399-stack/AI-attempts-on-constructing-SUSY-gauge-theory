import ActualOldOrdinaryOriginalTuplePath432
import OriginalActualNativeSameLiftSeam851
/-! The literal arbitrary translated original AP cut is not
discarded in grouping. Translate actual site by cut+1; cut read
becomes the standard stored N−1 read of the same native path,
including inverse stored predecessor. Actual same integer lift,
not merely equal torus endpoints, gives identical AP. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualNativeSameLiftSeam851
open XuGap.ActualNativeSignedPathSeam948
open XuGap.ActualNativePathEdit948
open scoped BigOperators
set_option maxHeartbeats 1500000
variable {N:ℕ}[NeZero N]

def actualOldOrdinaryOriginalAPTranslate432(cut x:Fin 4→ZMod N):Site N:=
  fromNativeSite (fun j=>x j-cut j-1)

theorem actualOldOrdinaryOriginalAPTranslateCoord432(cut x:Fin 4→ZMod N)(j:Fin 4):
    toNativeSite (actualOldOrdinaryOriginalAPTranslate432 cut x) j=x j-cut j-1:=
  fromNativeSiteCoord _ j

theorem actualOldOrdinaryOriginalAPTranslateStep432(cut x:Fin 4→ZMod N)(s:Step):
    actualOldOrdinaryOriginalAPTranslate432 cut (actualOldOrdinaryOriginalStepEnd432 N x s)=
      stepEnd (actualOldOrdinaryOriginalAPTranslate432 cut x) s:=by
  apply siteCoordInjective
  intro j
  change toNativeSite (actualOldOrdinaryOriginalAPTranslate432 cut
    (actualOldOrdinaryOriginalStepEnd432 N x s)) j=
    toNativeSite (stepEnd (actualOldOrdinaryOriginalAPTranslate432 cut x) s) j
  rw [actualOldOrdinaryOriginalAPTranslateCoord432,←actualOldOrdinaryOriginalTupleStep432]
  cases s <;> simp only [actualOldOrdinaryOriginalStepEnd432,Pi.add_apply,Pi.sub_apply,
    actualOldOrdinaryOriginalAPTranslateCoord432] <;> ring

theorem actualOldOrdinaryOriginalAPNegOneVal432(z:ZMod N):z.val+1=N↔z=-1:=by
  cases N with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ n=>
    constructor
    · intro h
      have hv:z.val=n:=by omega
      rw [←ZMod.natCast_zmod_val z,hv]
      apply (show ((n:ℕ):ZMod (n+1))=(-1:ZMod (n+1)) from by
        have hh:((n+1:ℕ):ZMod (n+1))=0:=ZMod.natCast_self (n+1)
        push_cast at hh
        exact eq_neg_of_add_eq_zero_left hh)
    · intro h
      rw [h,ZMod.val_neg_one]

theorem actualOldOrdinaryOriginalAPPositive432(cut x:Fin 4→ZMod N)(i:Fin 4):
    actualOldOrdinaryOriginalStoredAP432 N cut x (.inl i)=
      spinSeam (actualOldOrdinaryOriginalAPTranslate432 cut x) i:=by
  unfold actualOldOrdinaryOriginalStoredAP432 actualOldOrdinaryOriginalStoredRead432 spinSeam
  dsimp only []
  have htest:((coord (actualOldOrdinaryOriginalAPTranslate432 cut x) i).val+1=N)↔x i=cut i:=by
    let y:=actualOldOrdinaryOriginalAPTranslate432 cut x
    have hval:(toNativeSite y i).val=(coord y i).val:=by
      unfold toNativeSite
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (coord y i).isLt]
    change (coord y i).val+1=N↔_
    rw [←hval,actualOldOrdinaryOriginalAPNegOneVal432,actualOldOrdinaryOriginalAPTranslateCoord432]
    constructor <;> intro h
    · have hh:x i=cut i:=by linear_combination h
      exact hh
    · rw [h,sub_self,zero_sub]
  simp only [htest]

theorem actualOldOrdinaryOriginalAPStepEq432(cut x:Fin 4→ZMod N)(s:Step):
    actualOldOrdinaryOriginalStoredAP432 N cut x s=
      signedSeam (actualOldOrdinaryOriginalAPTranslate432 cut x) s:=by
  cases s with
  | inl i=>exact actualOldOrdinaryOriginalAPPositive432 cut x i
  | inr i=>
    change actualOldOrdinaryOriginalStoredAP432 N cut
      (actualOldOrdinaryOriginalStepEnd432 N x (.inr i)) (.inl i)=_
    rw [actualOldOrdinaryOriginalAPPositive432,actualOldOrdinaryOriginalAPTranslateStep432]
    rfl

theorem actualOldOrdinaryOriginalPathAPEq432(cut x:Fin 4→ZMod N)(p:List Step):
    actualOldOrdinaryOriginalPathAP432 N cut x p=
      signedPathSeam (actualOldOrdinaryOriginalAPTranslate432 cut x) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualOldOrdinaryOriginalPathAP432,signedPathSeam,
      actualOldOrdinaryOriginalAPStepEq432,ih,actualOldOrdinaryOriginalAPTranslateStep432]

theorem actualOldOrdinaryOriginalPathAPSameLift432(cut x:Fin 4→ZMod N)(p q:List Step)
    (h:SameLift p q):
    actualOldOrdinaryOriginalPathAP432 N cut x p=actualOldOrdinaryOriginalPathAP432 N cut x q:=by
  rw [actualOldOrdinaryOriginalPathAPEq432,actualOldOrdinaryOriginalPathAPEq432]
  exact sameLiftSeam _ p q h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAPTranslateCoord432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAPTranslateStep432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAPNegOneVal432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAPPositive432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAPStepEq432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalPathAPEq432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalPathAPSameLift432
