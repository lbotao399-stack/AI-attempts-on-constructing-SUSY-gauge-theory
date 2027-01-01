import ActualHistoryExteriorSignedAction432

/-! Exact analytic sharp inverse of the actual signed face action.
No pointwise Hermitian adjoint at a complex momentum. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHistSignedMomentumNeg432 (σ:HistSignedCoord)(p:HistMomentum):
    histSignedMomentum σ (-p)= -histSignedMomentum σ p:=by
  funext i
  unfold histSignedMomentum
  simp

theorem actualHistCohomologicalSharpMul432 (r:ℕ)(σ:HistSignedCoord)(p:HistMomentum):
    (histCohomologicalAction r σ (-p))ᵀ*histCohomologicalAction r σ p=1:=by
  ext I J
  simp only [Matrix.mul_apply,Matrix.transpose_apply,actualHistCohomologicalActionEntry432]
  rw [Finset.sum_eq_single (actualHistFaceImage432 r σ.1 I)]
  · by_cases h:I=J
    · subst J
      simp [actualHistFacePhaseSharp432, mul_comm]
    · have he:actualHistFaceImage432 r σ.1 I≠actualHistFaceImage432 r σ.1 J:=
        fun hh=>h ((actualHistFaceImage432 r σ.1).injective hh)
      simp [he,h,Matrix.one_apply]
  · intro K _ hK
    simp [hK]
  · simp

theorem actualHistCohomologicalInverse432 (r:ℕ)(σ:HistSignedCoord)(p:HistMomentum):
    (histCohomologicalAction r σ p)⁻¹=(histCohomologicalAction r σ (-p))ᵀ:=by
  let A:=histCohomologicalAction r σ p
  let B:=(histCohomologicalAction r σ (-p))ᵀ
  have h:B*A=1:=actualHistCohomologicalSharpMul432 r σ p
  have hd:IsUnit A.det:=by
    have hh:=congrArg Matrix.det h
    rw [Matrix.det_mul,Matrix.det_one] at hh
    apply isUnit_iff_ne_zero.mpr
    intro hz
    rw [hz,mul_zero] at hh
    exact zero_ne_one hh
  calc
    A⁻¹=1*A⁻¹:=by simp
    _=(B*A)*A⁻¹:=by rw [h]
    _=B:=by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hd,Matrix.mul_one]

theorem actualHistDnextStarSignedCovariance432 (r:ℕ)(σ:HistSignedCoord)(p:HistMomentum):
    (histCohomologicalAction r σ p)⁻¹*histDnextStar r (histSignedMomentum σ p)=
      histDnextStar r p*(histCohomologicalAction (r+1) σ p)⁻¹:=by
  have h:=congrArg Matrix.transpose (actualHistDnextSignedCovariance432 r σ (-p))
  simpa [Matrix.transpose_mul,actualHistSignedMomentumNeg432,histDnextStar,
    actualHistCohomologicalInverse432] using h

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistCohomologicalInverse432
#print axioms Step17Source.Occupied.HardTwo.actualHistDnextStarSignedCovariance432
