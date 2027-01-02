import ActualOldNativeStationarySignedLiftMoment432

/-! The literal signed-cover channel average on the ordinary scalar
stationary quadratic sector. Its compensating coefficient is computed
from that same average and the actual old modified-history Fourier metric.
No separate fitted diagonal-moment hypothesis. The original measured
H-channel bank still must be identified with this signed-cover average. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851

theorem actualOldNativeStationarySignedIoutZero432
    (J : ℕ) (steps : List ActualOrdinaryHistoryStep)
    (hAd : ActualHistUniformAdmission432 J steps) (hJ : 1 ≤ J)
    (κmin : ℝ) (hmin : 0 < κmin) (hκ : ∀ s ∈ steps, κmin ≤ s.κ)
    (σ : ℝ) (hσ : 0 ≤ σ) (T : LiftVector → HistTwo → HistTwo → ℝ)
    (hT : ∀ i j, Summable (fun z => |T z i j|)) (i0 i j : HistTwo) :
    Summable (fun z => actualOldNativeStationaryIoutCoeff432 steps σ
      (actualOldNativeStationarySignedLiftRout432 T) i0 z i j) ∧
      (∑' z, actualOldNativeStationaryIoutCoeff432 steps σ
        (actualOldNativeStationarySignedLiftRout432 T) i0 z i j) = 0 := by
  apply actualOldNativeStationaryIoutMomentZero432 J steps hAd hJ κmin hmin hκ σ hσ
  · intro k l
    exact actualOldNativeStationarySignedLiftRoutAbs432 T hT k l
  · intro k l
    exact actualOldNativeStationarySignedLiftMomentCommon432 T hT k l i0

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationarySignedIoutZero432
