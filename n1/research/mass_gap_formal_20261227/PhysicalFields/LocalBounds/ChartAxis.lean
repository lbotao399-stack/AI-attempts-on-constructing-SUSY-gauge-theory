import LocalBounds.BoostCover
import LocalBounds.TransferExtension
/-! The lower Pauli sign gives positive second spatial coordinate in this chart. -/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose UniformGradient BoostCover
set_option maxHeartbeats 950000

def Compose.chartSpin (z : ℂ) : UniformGradient.Z :=
  (((Real.sqrt (den z))⁻¹ : ℝ) : ℂ) • ((1,z) : UniformGradient.Z)

theorem Compose.chart_coordinate (z : ℂ) (k : Momentum) :
    rayCoordinate (chartSpin z) k = nullDir z k := by
  have h := congrArg Complex.re (ray_coordinate (chartSpin z) k)
  rw [Complex.ofReal_re] at h
  rw [h,null_apply,chartSpin,ray_scale,Complex.conj_ofReal,← Complex.ofReal_mul,
    ← mul_inv,← sq,Real.sq_sqrt (den_pos z).le,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  have hden := (den_pos z).ne'
  simp only [ray,bar,symbol,Complex.conj_re,Complex.conj_im,Complex.mul_re,
    Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
    Complex.I_re,Complex.I_im]
  field_simp
  unfold den
  ring

theorem Compose.chart_normalized (z : ℂ) : direction (chartSpin z) 0 = 1 := by
  unfold direction
  rw [← ray_coordinate,Complex.ofReal_re,chart_coordinate,null_apply]
  simp [UniformGradient.axis,EuclideanSpace.single_apply]

#print axioms XuGap.Compose.chart_coordinate
#print axioms XuGap.Compose.chart_normalized
end XuGap
