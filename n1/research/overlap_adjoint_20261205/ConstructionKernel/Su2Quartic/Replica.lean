import Su2Quartic.Marginal

/-! Two independent copies on exactly the same coarse links, with all source-free factors in each copy. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


open ActualU1GaugeContinuityU01 ActualU2GaugeMass
variable [NeZero n] {β m : ℝ} {V : Config n}

variable {f g : Config (n*3) → ℂ}

theorem replica_inside (hp : 0 < partition β m V)
    (hf : Block.Bounded (n*3) f) (hg : Block.Bounded (n*3) g) (U : Config (n*3)) :
    expectation β m V (fun W => (f U - f W) * (g U - g W)) =
      f U * g U - (expectation β m V f * g U + expectation β m V g * f U) +
      expectation β m V (fun W => f W * g W) := by
  have he (W : Config (n*3)) : (f U - f W) * (g U - g W) =
      f U * g U - (f W * g U + g W * f U) + f W * g W := by ring
  have h1 := hf.mul (bounded_continuous (continuous_const (y:=g U)))
  have h2 := hg.mul (bounded_continuous (continuous_const (y:=f U)))
  have h3 := bounded_continuous (n:=n*3) (continuous_const (y:=f U * g U))
  simp only [he]
  rw [expect_add (difference_bounded h3 (h1.add h2)) (hf.mul hg),
      expect_sub h3 (h1.add h2),expect_const hp,expect_add h1 h2,expect_mul,expect_mul]

theorem replica_covariance (hp : 0 < partition β m V)
    (hf : Block.Bounded (n*3) f) (hg : Block.Bounded (n*3) g) :
    expectation β m V (fun U => expectation β m V
      (fun W => (f U - f W) * (g U - g W))) =
      2 * (expectation β m V (fun U => f U * g U) - expectation β m V f * expectation β m V g) := by
  let A := expectation β m V f
  let B := expectation β m V g
  let D := expectation β m V (fun U => f U * g U)
  have h1 := hg.mul (bounded_continuous (continuous_const (y:=A)))
  have h2 := hf.mul (bounded_continuous (continuous_const (y:=B)))
  have h3 := bounded_continuous (n:=n*3) (continuous_const (y:=D))
  simp only [replica_inside hp hf hg, mul_comm (expectation β m V f) (g _),
    mul_comm (expectation β m V g) (f _)]
  rw [expect_add (difference_bounded (hf.mul hg) (h1.add h2)) h3,
      expect_sub (hf.mul hg) (h1.add h2),expect_const hp,expect_add h1 h2,expect_mul,expect_mul]
  dsimp only [A,B,D]
  ring

theorem original_replicas (hm : 0 ≤ m) (hp : 0 < partition β m V) (i j k r : Slot n) :
    expectation β m V (fun U => expectation β m V (fun W =>
      (responseMatrix β m U i j - responseMatrix β m W i j) *
      (responseMatrix β m U k r - responseMatrix β m W k r))) =
      2 * pairCov β m V i j k r :=
  replica_covariance hp (entry_bounded β hm i j) (entry_bounded β hm k r)

end XuGap.Su2Construction.Quartic
end
