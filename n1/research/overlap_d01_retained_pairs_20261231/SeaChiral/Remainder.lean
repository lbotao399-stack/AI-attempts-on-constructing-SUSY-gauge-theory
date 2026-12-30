import SeaChiral.Joint

/-! The square root of a vacuum increment controls variation with either divisor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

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

theorem remainder {z y η D H P K : ℝ} (hz : 0 < z)
    (hη : 0 < η) (hu : η ≤ 1) (hk : 0 ≤ K) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hp : D ≤ P) (hq : H ≤ P) (h : y ≤ (1+K*η^2)*z) :
    (D/η + D/2 + H) * (y-z) + 2*η * H * y ≤ (2 + 5*K) * P * η * z := by
  have pp := hd.trans hp
  have df : y-z ≤ K*η^2*z := by linarith only [h]
  have le : η^2 ≤ η := by nlinarith only [hη,hu]
  have rd : y ≤ (1+K)*z := by
    apply h.trans
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_of_le_one_right hk (le.trans hu))) hz.le
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left df (by positivity))
    (mul_le_mul_of_nonneg_left rd (by positivity)))
  calc
    _ = (D*K*η + (D/2+H)*K*η^2 + 2*η*H*(1+K))*z := by field_simp;ring
    _ ≤ (P*K*η + (P/2+P)*K*η + 2*η*P*(1+K))*z := by gcongr
    _ ≤ _ := by linarith only [show 0 ≤ P*K*η*z by positivity]

theorem exponential_budget {r : FixedRegulator} {t τ K w : ℝ} (hK : 0 ≤ K)
    (hw : w ≤ Real.exp (-2*τ)) (h : Budget r t (costAt K w τ)) :
    Budget r t (2*K*Real.exp (-τ)^2) := by
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (volume_pos r).le
  apply add_le_add le_rfl
  rw [costAt,sq,← Real.exp_add,show -τ+-τ = -2*τ by ring]
  linarith only [mul_le_mul_of_nonneg_left hw hK]

#print axioms XuGap.SeaChiral.remainder
#print axioms XuGap.SeaChiral.exponential_budget

end XuGap.SeaChiral
