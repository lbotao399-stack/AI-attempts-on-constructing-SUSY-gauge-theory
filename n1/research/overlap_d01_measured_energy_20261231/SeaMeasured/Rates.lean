import SeaMeasured.Divisor

/-! Add the physical normalization tax without requiring a velocity estimate for the vacuum. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
theorem contact_rate {t x y A B P K η : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 0 ≤ t) (h : t ≤ η) (u : η ≤ 1) (hk : 0 ≤ K) (hp : 0 ≤ P)
    (src : y ≤ (1+K*η^2)*x) (a : A ≤ P*y) (b : B/x ≤ (2+5*K)*P*η) :
    (B + (t*A + 2*(y-x)*P))/x ≤ (3+8*K)*P*η := by
  have he := ht.trans h
  have paper : η^2 ≤ η := by nlinarith only [he,u]
  have m : y ≤ (1+K)*x :=
    src.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_of_le_one_right hk (paper.trans u))) hx.le)
  have top : t*A ≤ η*(P*((1+K)*x)) :=
    (mul_le_mul_of_nonneg_left a ht).trans
      (mul_le_mul h (mul_le_mul_of_nonneg_left m hp) (mul_nonneg hp hy.le) he)
  have om : y-x ≤ K*η*x := by
    linarith only [src,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left paper hk) hx.le]
  apply (div_le_iff₀ hx).2
  linarith only [top,(div_le_iff₀ hx).1 b,mul_le_mul_of_nonneg_right om hp]

#print axioms XuGap.SeaMeasured.contact_rate

end XuGap.SeaMeasured
