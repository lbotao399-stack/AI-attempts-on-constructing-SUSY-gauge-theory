import YM.Push.STATIONARY_UNIFORM.Travel
import YM.Extra.ITERATION_NO_LOSS.Sums
import YM.CF.Matter.Rep

/-! Explicit reserve for the actual authored normalized travel cost.
This extracts the numerical part of Laic.ventAllow without importing
the full physical Laic/Pock stack. The physical path jet itself is the
existing actual travel_jets on the same raw gauge field. -/
noncomputable section
set_option autoImplicit false
namespace YM.CF.Laic
open YM YM.CF.SU Push.Uniform Extra.Iteration
open scoped Matrix.Norms.Frobenius

theorem actualAuthorTravelCostReserve432 (N : ℕ) (C η : ℝ)
    (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ R : ℕ, travelCost SU.group N (8*(R+1)) C ≤
      ((N.factorial:ℝ) * (Real.exp 1 * ‖(1:SU.group.Mat)‖) *
        (1+9*(2:ℝ)^N)^N * (1+C)^N * momentPrice N η) *
          Real.exp (η*R) := by
  intro R
  let u : ℝ := 1+9*(2:ℝ)^N
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hR : 0 ≤ (R:ℝ) := Nat.cast_nonneg _
  have hpoly : 1+(2:ℝ)^N*(1+(8*(R+1):ℕ)) ≤ u*(1+R) := by
    push_cast
    dsimp [u]
    nlinarith only [mul_nonneg (show 0 ≤ (2:ℝ)^N by positivity) hR,hR]
  have hcost : travelCost SU.group N (8*(R+1)) C ≤
      ((N.factorial:ℝ)*(Real.exp 1*‖(1:SU.group.Mat)‖)*u^N*(1+C)^N) *
        (1+(R:ℝ))^N := by
    unfold travelCost composeCost
    calc
      _ ≤ (N.factorial:ℝ) * ((Real.exp 1*‖(1:SU.group.Mat)‖)*
        (u*(1+R))^N)*(1+C)^N := by gcongr
      _ = _ := by rw [mul_pow]; ring
  apply hcost.trans
  calc
    _ ≤ ((N.factorial:ℝ)*(Real.exp 1*‖(1:SU.group.Mat)‖)*u^N*(1+C)^N) *
        (momentPrice N η*Real.exp (η*R)) :=
      mul_le_mul_of_nonneg_left (spendMoment N hη hR) (by positivity)
    _ = _ := by dsimp [u]; ring

end YM.CF.Laic
