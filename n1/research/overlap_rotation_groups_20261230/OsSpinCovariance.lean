import OsSpinFrame
import OsSpinClaim

/-!
# Commutation with the unit heat operator gives covariance at every real time
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : ℝ≥0 → H →L[ℂ] H}
variable {U : E4 → H ≃ₗᵢ[ℂ] H} {W : rotations →* (H ≃ₗᵢ[ℂ] H)}

theorem all_covariant (r : Translations P U)
    (b : ∀ A s v, W A (P s v) = P s (W A v))
    (m : ∀ A, ∀ x : tangent, ∀ v, W A (U x v) = U (lorentz A.val x) (W A v))
    (A : rotations) (x : E4) (v : H) : W A (U x v) = U (lorentz A.val x) (W A v) := by
  let B := (W A).toContinuousLinearEquiv.toContinuousLinearMap
  have j : Commute B (P 1) := ContinuousLinearMap.ext (b A 1)
  have q (t : ℝ) : W A (U (time t) v) = U (time t) (W A v) := by
    rw [time_as_smul]
    exact r.realTime.commute B j t v
  have e (y : tangent) (t : ℝ) :
      W A (U (y.val + time t) v) = U (lorentz A.val (y.val + time t)) (W A v) := by
    rw [r.trans_add,m,q,map_add,turns_time,r.trans_add]
  simpa only [recombine] using e (spatial x) (x 0)

#print axioms OsReflection.all_covariant
end OsReflection
