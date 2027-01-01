import SeaMeasured.Coordinate

/-! At half the microscopic probe the local price has no inverse mesh loss. -/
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
variable (r : FixedRegulator) {τ K w : ℝ}
variable (hu : probeMass r τ ≤ 1) (hb : Budget r (probeMass r τ) (costAt K w τ))
def probe (r : FixedRegulator) (τ : ℝ) := probeMass r τ / 2
def unitPrice (r : FixedRegulator) (K : ℝ) := 4 * K / (3 * (periodOf r)^4)

theorem probe_between (τ : ℝ) : 0 < probe r τ ∧ probe r τ < probeMass r τ := by
  unfold probe
  exact ⟨half_pos (probe_pos r τ),half_lt_self (probe_pos r τ)⟩

theorem unitPrice_nn (hK : 0 ≤ K) : 0 ≤ unitPrice r K := by
  unfold unitPrice
  positivity

include hu hb in
theorem cap_at_probe (hK : 0 ≤ K) (hw : w ≤ Real.exp (-2*τ)) :
    capacity r (probe r τ) (probeMass r τ) ≤
    unitPrice r K * SeaZero.volume r (probe r τ) := by
  obtain ⟨ht,u⟩ := probe_between r τ
  have hs := surplus r hu hb ht.le u.le
  have h := div_le_div_of_nonneg_right hs (scaleD_pos r ht u).le
  rw [mul_div_right_comm (costAt K w τ),probe,half_scale,rescale_weight] at h
  change (SeaZero.volume r (probeMass r τ) - SeaZero.volume r (probeMass r τ / 2)) /
      scaleD r (probeMass r τ / 2) (probeMass r τ) ≤ _
  rw [half_scale]
  refine h.trans ?_
  apply (mul_le_mul_of_nonneg_right _ (volume_pos r).le).trans
    (mul_le_mul_of_nonneg_left (volume_order r le_rfl ht.le (u.le.trans hu)) (unitPrice_nn r hK))
  unfold unitPrice
  exact div_le_div_of_nonneg_right (by linarith only [prefactor_bound hK hw]) (by positivity)

#print axioms XuGap.SeaMeasured.probe
#print axioms XuGap.SeaMeasured.unitPrice
#print axioms XuGap.SeaMeasured.probe_between
#print axioms XuGap.SeaMeasured.unitPrice_nn
#print axioms XuGap.SeaMeasured.cap_at_probe

end XuGap.SeaMeasured
