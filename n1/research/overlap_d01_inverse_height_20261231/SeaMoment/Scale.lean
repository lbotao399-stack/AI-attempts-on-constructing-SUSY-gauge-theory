import SeaMoment.Microscopic

/-! The vacuum cost at the small comparison mass on a fixed physical period. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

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
open SeaEndpoint
variable (r : FixedRegulator) {t K w : ℝ}

def periodOf (r : FixedRegulator) := (r.geometry.n:ℝ) * r.spacing
def probeMass (r : FixedRegulator) (t : ℝ) := r.spacing^2 * Real.exp (-t)
def costAt (K w t : ℝ) := K * (Real.exp (-2*t) + w)

theorem sites_pos : 0 < (r.geometry.n:ℝ) := by
  exact_mod_cast (show 0 < r.geometry.n from lt_of_lt_of_le (by decide) r.geometry.lower)

theorem period_pos : 0 < periodOf r := mul_pos (sites_pos r) r.spacing_pos

theorem probe_pos (t : ℝ) : 0 < probeMass r t :=
  mul_pos (pow_pos r.spacing_pos _) (Real.exp_pos _)

theorem probe_le (ht : 0 ≤ t) (ha : r.spacing ≤ 1) : probeMass r t ≤ 1 := by
  have h := r.spacing_pos
  have e : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact mul_le_one₀ (by nlinarith : r.spacing^2 ≤ 1) (Real.exp_pos _).le e

theorem period_formula (K w t : ℝ) :
    costAt K w t / (12 * (r.geometry.n:ℝ)^4 * (probeMass r t)^2) =
    K * (1 + w * Real.exp (2*t)) / (12 * (periodOf r)^4) := by
  have hn := sites_pos r
  have ha := r.spacing_pos
  have e := Real.exp_pos t
  rw [costAt,periodOf,probeMass,neg_mul,Real.exp_neg,Real.exp_neg,show Real.exp (2*t) = Real.exp t ^ 2 by rw [two_mul,Real.exp_add,pow_two]]
  field_simp
  ring_nf
  simp

#print axioms XuGap.SeaMoment.periodOf
#print axioms XuGap.SeaMoment.probeMass
#print axioms XuGap.SeaMoment.costAt
#print axioms XuGap.SeaMoment.sites_pos
#print axioms XuGap.SeaMoment.period_pos
#print axioms XuGap.SeaMoment.probe_pos
#print axioms XuGap.SeaMoment.probe_le
#print axioms XuGap.SeaMoment.period_formula

end XuGap.SeaMoment
