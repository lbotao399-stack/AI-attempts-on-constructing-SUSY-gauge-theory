import SeaLocal.Bounds

/-! Combine two successive increments without charging either twice. Exact scalar criterion for a free split. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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

theorem split_iff {D R z : ℝ} (hd : 0 < D) (hr : 0 < R) :
    R*(R+2*z) ≤ D ↔ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      1/(2*R) * a + (R/2+z)*(b/D) ≤ (a+b)/(2*R) := by
  constructor
  · intro h a b _ hb
    have e : (R/2+z) / D ≤ 1/(2*R) := by
      rw [div_le_div_iff₀ hd (by positivity)]
      linarith
    linarith only [show ((R/2+z)/D)*b ≤ (1/(2*R))*b from mul_le_mul_of_nonneg_right e hb,
      show (R/2+z)*(b/D) = ((R/2+z)/D)*b by ring,
      show (a+b)/(2*R) = (1/(2*R))*(a+b) by ring]
  · intro h
    have e := h 0 D le_rfl hd.le
    rw [mul_zero, zero_add, div_self hd.ne',mul_one,zero_add,le_div_iff₀ (by positivity)] at e
    linarith only [e]

def balance (D z : ℝ) := Real.sqrt (D + z^2) - z

theorem balance_spec {D z : ℝ} (hd : 0 < D) (hz : 0 ≤ z) :
    0 < balance D z ∧ balance D z * (balance D z + 2*z) = D ∧
    ∀ R : ℝ, 0 < R → (R*(R+2*z) ≤ D ↔ R ≤ balance D z) := by
  have e := Real.sq_sqrt (show 0 ≤ D+z^2 by positivity)
  have h : 0 < balance D z := by
    unfold balance
    nlinarith [Real.sqrt_nonneg (D+z^2)]
  have d : balance D z * (balance D z + 2*z) = D := by
    unfold balance
    linarith only [e]
  refine ⟨h,d,fun R hr => ?_⟩
  have u : 0 < R + balance D z + 2*z := by positivity
  constructor
  · intro a
    apply le_of_mul_le_mul_left _ u
    linarith only [d,a]
  · intro a
    linarith only [d,mul_le_mul_of_nonneg_left a u.le]

#print axioms XuGap.SeaLocal.split_iff
#print axioms XuGap.SeaLocal.balance
#print axioms XuGap.SeaLocal.balance_spec

end XuGap.SeaLocal
