import ActualOldNativeStationaryPlaneReflectionMoment432
/-! The actual positive two-form plane conventions. The signed
hypercubic channel includes both sign flips and orientation of the
permuted ordered face; orientation does not survive the diagonal
scalar moment. This is a literal finite action on HistTwo, prior to
identifying the measured original stationary tensor with it. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
def actualOldNativePlaneMin432(I:HistTwo):Fin 4:=
  I.val.min' (Finset.card_pos.mp (by rw [I.property]; decide))
def actualOldNativePlaneMax432(I:HistTwo):Fin 4:=
  I.val.max' (Finset.card_pos.mp (by rw [I.property]; decide))
def actualOldNativePlaneOrientation432(p:Equiv.Perm (Fin 4))(I:HistTwo):ℝ:=
  if p (actualOldNativePlaneMin432 I)<p (actualOldNativePlaneMax432 I) then 1 else -1
theorem actualOldNativePlaneOrientationSq432(p:Equiv.Perm (Fin 4))(I:HistTwo):
    actualOldNativePlaneOrientation432 p I*actualOldNativePlaneOrientation432 p I=1:=by
  unfold actualOldNativePlaneOrientation432
  split <;> norm_num

/-- Full actual oriented scalar pair channel: average of the source
over all 16 sign channels and all 24 coordinate permutations.
The orientation of each physical positive face is retained. -/
def actualOldNativeOrientedPlaneChannelAverage432(T:HistTwo→HistTwo→ℝ)(I J:HistTwo):ℝ:=
  (1/24:ℝ)*∑p:Equiv.Perm (Fin 4),
    actualOldNativePlaneOrientation432 p I*actualOldNativePlaneOrientation432 p J*
      actualOldNativePlaneReflectionAverage432 T (actualOldNativePlanePermutation432 p I)
        (actualOldNativePlanePermutation432 p J)
theorem actualOldNativeOrientedPlaneAverageEq432(T:HistTwo→HistTwo→ℝ)(I J:HistTwo):
    actualOldNativeOrientedPlaneChannelAverage432 T I J=
      actualOldNativePlaneChannelAverage432 T I J:=by
  unfold actualOldNativeOrientedPlaneChannelAverage432 actualOldNativePlaneChannelAverage432
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases he:I=J
  · subst J
    rw [actualOldNativePlaneOrientationSq432,one_mul]
  · have hp:actualOldNativePlanePermutation432 p I≠actualOldNativePlanePermutation432 p J:=
      fun h=>he (actualOldNativePlanePermutationInjective432 p h)
    simp only [actualOldNativePlaneReflectionAverageDiagonal432,hp,if_false,mul_zero]

theorem actualOldNativeOrientedPlaneAverageCommon432(T:HistTwo→HistTwo→ℝ)(I J:HistTwo):
    actualOldNativeOrientedPlaneChannelAverage432 T I J=
      if I=J then (1/6:ℝ)*∑K:HistTwo,T K K else 0:=by
  rw [actualOldNativeOrientedPlaneAverageEq432,actualOldNativePlaneChannelAverageCommon432]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePlaneOrientationSq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrientedPlaneAverageCommon432
