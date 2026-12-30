import XuGap.SeaResolved
import XuGap.SharpLowNative

/-!
# The whole measured slice is a true kinetic eigenspace

The squared variable in the original-link Ward resolution names the
entire slice, even when the eigenvalues coincide. A value outside the
spectrum just gives the zero operator.
-/

noncomputable section
open LinearMap XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.Measured.Sea
open scoped Matrix
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] (U : Config n) {β : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) (t : ℝ)

theorem right_level :
    square U * H.P t = (t:ℂ) • H.P t := by
  have he := (H.fibre t).right
  rw [level,sub_mul,Algebra.smul_mul_assoc,one_mul,sub_eq_zero] at he
  exact he

include ha

theorem original_square (x : Fine n) :
    kinetic U x = Matrix.toEuclideanLin (square U) x := by
  rw [kinetic,comp_apply,dirac,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← square_actual U ha]
  apply PiLp.ext
  intro i
  change ((overlap U)ᴴ *ᵥ ((overlap U) *ᵥ ⇑x)) i = _
  rw [Matrix.mulVec_mulVec]
  rfl

theorem height_mode (x : Fine n) :
    kinetic U (Matrix.toEuclideanLin (H.P t) x) =
      (t:ℂ) • (Matrix.toEuclideanLin (H.P t) x) := by
  rw [original_square U ha]
  apply PiLp.ext
  intro i
  change (square U *ᵥ (H.P t *ᵥ ⇑x)) i = _
  rw [Matrix.mulVec_mulVec,right_level,Matrix.smul_mulVec_assoc]
  rfl

#print axioms XuGap.SharpLow.right_level
#print axioms XuGap.SharpLow.original_square
#print axioms XuGap.SharpLow.height_mode

end XuGap.SharpLow
