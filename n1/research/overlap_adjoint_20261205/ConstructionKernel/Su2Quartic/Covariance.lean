import Su2Quartic.Coefficients

/-! Bilinear covariance for the same lifted law and all ordered retained spin, color and site labels. -/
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

omit [NeZero n] in
theorem difference_bounded (hf : Block.Bounded (n*3) f) (hg : Block.Bounded (n*3) g) :
    Block.Bounded (n*3) (fun U => f U - g U) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add
    ((bounded_continuous (continuous_const (y:=(-1:ℂ)))).mul hg)

theorem covariance_identity (hp : 0 < partition β m V)
    (hf : Block.Bounded (n*3) f) (hg : Block.Bounded (n*3) g) :
    expectation β m V (fun U => (f U - expectation β m V f) * (g U - expectation β m V g)) =
      expectation β m V (fun U => f U * g U) - expectation β m V f * expectation β m V g := by
  let A := expectation β m V f
  let B := expectation β m V g
  have ca := bounded_continuous (n:=n*3) (continuous_const (y:=A))
  have cb := bounded_continuous (n:=n*3) (continuous_const (y:=B))
  have ha : expectation β m V (fun U => (g U - B) * A) = 0 := by
    rw [expect_mul,expect_sub hg cb,expect_const hp,show expectation β m V g = B from rfl,
      sub_self,zero_mul]
  have he (U : Config (n*3)) : (f U - A) * (g U - B) =
      f U * g U - f U * B - (g U - B) * A := by ring
  change expectation β m V (fun U => (f U - A) * (g U - B)) = _
  simp only [he]
  rw [expect_sub (difference_bounded (hf.mul hg) (hf.mul cb)) ((difference_bounded hg cb).mul ca),
    ha,sub_zero,expect_sub (hf.mul hg) (hf.mul cb),expect_mul]

/-- Bilinear covariance. There is no conjugation in the exterior product. -/
def pairCov (β m : ℝ) (V : Config n) (i j k r : Slot n) : ℂ :=
  expectation β m V (fun U => responseMatrix β m U i j * responseMatrix β m U k r) -
    quadratic β m V i j * quadratic β m V k r

def vertex (β m : ℝ) (V : Config n) (i j k r : Slot n) : ℂ :=
  pairCov β m V i j k r - pairCov β m V i k j r + pairCov β m V i r j k

theorem pair_center (hm : 0 ≤ m) (hp : 0 < partition β m V) (i j k r : Slot n) :
    expectation β m V (fun U => (responseMatrix β m U - quadratic β m V) i j *
      (responseMatrix β m U - quadratic β m V) k r) = pairCov β m V i j k r :=
  covariance_identity hp (entry_bounded β hm i j) (entry_bounded β hm k r)

end XuGap.Su2Construction.Quartic
end
