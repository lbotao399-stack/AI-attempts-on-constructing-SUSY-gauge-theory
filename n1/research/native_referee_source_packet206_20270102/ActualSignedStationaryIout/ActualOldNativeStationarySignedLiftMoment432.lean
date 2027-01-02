import ActualOldNativeStationaryOrientedPlaneMoment432
import ActualOldNativeStationaryScalarCompensation432
/-! True lifted ordinary scalar moment under signed coordinate
reindexing. All original cover displacements are retained; absolute
summability permits reindex and finite channel summation. Actual measured
numerical Rout must be identified with this physical signed channel bank
by its original source, not by an external moment fit. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
def actualOldNativeSignedLiftEquiv432(p:Equiv.Perm (Fin 4))(b:Fin 4→Bool):LiftVector≃LiftVector where
  toFun z i:=if b i then -(z (p i)) else z (p i)
  invFun z i:=if b (p.symm i) then -(z (p.symm i)) else z (p.symm i)
  left_inv z:=by
    funext i
    simp only [Equiv.apply_symm_apply]
    cases h:b (p.symm i) <;> simp [h]
  right_inv z:=by
    funext i
    simp only [Equiv.symm_apply_apply]
    cases h:b i <;> simp [h]

def actualOldNativeStationarySignedLiftRout432(T:LiftVector→HistTwo→HistTwo→ℝ)
    (z:LiftVector)(I J:HistTwo):ℝ:=
  (1/24:ℝ)*∑p:Equiv.Perm (Fin 4),
    actualOldNativePlaneOrientation432 p I*actualOldNativePlaneOrientation432 p J*
    ((1/16:ℝ)*∑b:Fin 4→Bool,
      (actualOldNativePlaneSign432 b (actualOldNativePlanePermutation432 p I):ℝ)*
      (actualOldNativePlaneSign432 b (actualOldNativePlanePermutation432 p J):ℝ)*
      T (actualOldNativeSignedLiftEquiv432 p b z)
        (actualOldNativePlanePermutation432 p I) (actualOldNativePlanePermutation432 p J))

theorem actualOldNativeStationarySignedLiftRoutAbs432(T:LiftVector→HistTwo→HistTwo→ℝ)
    (hT:∀I J,Summable (fun z=>|T z I J|))(I J:HistTwo):
    Summable (fun z=>|actualOldNativeStationarySignedLiftRout432 T z I J|):=by
  let pTerm:=fun (p:Equiv.Perm (Fin 4))(b:Fin 4→Bool)(z:LiftVector)=>
      (actualOldNativePlaneSign432 b (actualOldNativePlanePermutation432 p I):ℝ)*
      (actualOldNativePlaneSign432 b (actualOldNativePlanePermutation432 p J):ℝ)*
      T (actualOldNativeSignedLiftEquiv432 p b z)
        (actualOldNativePlanePermutation432 p I) (actualOldNativePlanePermutation432 p J)
  have hBase(p:Equiv.Perm (Fin 4))(b:Fin 4→Bool):Summable (fun z=>|pTerm p b z|):=by
    have h:=((actualOldNativeSignedLiftEquiv432 p b).summable_iff).mpr
      (hT (actualOldNativePlanePermutation432 p I) (actualOldNativePlanePermutation432 p J))
    simp only [pTerm,abs_mul]
    exact h.mul_left _
  have hSum(p:Equiv.Perm (Fin 4)):Summable (fun z=>|∑b:Fin 4→Bool,pTerm p b z|):=by
    apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun z=>Finset.abs_sum_le_sum_abs _ _)
    exact summable_sum (fun b _=>hBase p b)
  have hWeighted(p:Equiv.Perm (Fin 4)):Summable (fun z=>
      |actualOldNativePlaneOrientation432 p I*actualOldNativePlaneOrientation432 p J*
        ((1/16:ℝ)*∑b:Fin 4→Bool,pTerm p b z)|):=by
    simp only [abs_mul]
    exact ((hSum p).mul_left |(1/16:ℝ)|).mul_left
      (|actualOldNativePlaneOrientation432 p I| * |actualOldNativePlaneOrientation432 p J|)
  unfold actualOldNativeStationarySignedLiftRout432
  simp only [abs_mul]
  apply Summable.mul_left
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun z=>Finset.abs_sum_le_sum_abs _ _)
  exact summable_sum (fun p _=>hWeighted p)

theorem actualOldNativeStationarySignedLiftMoment432(T:LiftVector→HistTwo→HistTwo→ℝ)
    (hT:∀I J,Summable (fun z=>|T z I J|))(I J:HistTwo):
    actualOldNativeStationaryScalarRoutMoment432 (actualOldNativeStationarySignedLiftRout432 T) I J=
      actualOldNativeOrientedPlaneChannelAverage432
        (fun K L=>actualOldNativeStationaryScalarRoutMoment432 T K L) I J:=by
  let pTerm:=fun (p:Equiv.Perm (Fin 4))(b:Fin 4→Bool)(z:LiftVector)=>
      (actualOldNativePlaneSign432 b (actualOldNativePlanePermutation432 p I):ℝ)*
      (actualOldNativePlaneSign432 b (actualOldNativePlanePermutation432 p J):ℝ)*
      T (actualOldNativeSignedLiftEquiv432 p b z)
        (actualOldNativePlanePermutation432 p I) (actualOldNativePlanePermutation432 p J)
  have hBase(p:Equiv.Perm (Fin 4))(b:Fin 4→Bool):Summable (pTerm p b):=by
    have h:=((actualOldNativeSignedLiftEquiv432 p b).summable_iff).mpr
      (hT (actualOldNativePlanePermutation432 p I) (actualOldNativePlanePermutation432 p J)).of_abs
    exact h.mul_left _
  unfold actualOldNativeStationaryScalarRoutMoment432 actualOldNativeStationarySignedLiftRout432
    actualOldNativeOrientedPlaneChannelAverage432 actualOldNativePlaneReflectionAverage432
  rw [tsum_mul_left, Summable.tsum_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [tsum_mul_left,tsum_mul_left,Summable.tsum_finsetSum]
    · congr 2
      apply Finset.sum_congr rfl
      intro b _
      rw [tsum_mul_left]
      have hEq: (∑'z:LiftVector,T (actualOldNativeSignedLiftEquiv432 p b z)
          (actualOldNativePlanePermutation432 p I) (actualOldNativePlanePermutation432 p J))=
          ∑'z:LiftVector,T z (actualOldNativePlanePermutation432 p I) (actualOldNativePlanePermutation432 p J):=
        (actualOldNativeSignedLiftEquiv432 p b).tsum_eq
          (fun z=>T z (actualOldNativePlanePermutation432 p I) (actualOldNativePlanePermutation432 p J))
      rw [hEq]
    · intro b _
      exact hBase p b
  · intro p _
    exact ((summable_sum (fun b _=>hBase p b)).mul_left _).mul_left _

theorem actualOldNativeStationarySignedLiftMomentCommon432(T:LiftVector→HistTwo→HistTwo→ℝ)
    (hT:∀I J,Summable (fun z=>|T z I J|))(I J i0:HistTwo):
    actualOldNativeStationaryScalarRoutMoment432 (actualOldNativeStationarySignedLiftRout432 T) I J=
      if I=J then actualOldNativeStationaryScalarRoutMoment432 (actualOldNativeStationarySignedLiftRout432 T) i0 i0 else 0:=by
  rw [actualOldNativeStationarySignedLiftMoment432 T hT I J,
    actualOldNativeStationarySignedLiftMoment432 T hT i0 i0]
  rw [actualOldNativeOrientedPlaneAverageCommon432,actualOldNativeOrientedPlaneAverageCommon432]
  simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationarySignedLiftRoutAbs432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationarySignedLiftMoment432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationarySignedLiftMomentCommon432
