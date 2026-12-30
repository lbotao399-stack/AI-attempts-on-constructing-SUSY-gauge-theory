import SeaLocal.Coordinate

/-! A bound for each coordinate from two actual vacuum integrals. -/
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
variable (r : FixedRegulator) {t y : ℝ} (ht : 0 < t) (u : t < y) (hy : y ≤ 1)

def capacity (r : FixedRegulator) (t y : ℝ) : ℝ :=
  (SeaZero.volume r y - SeaZero.volume r t) / (6*(r.geometry.n:ℝ)^4*t*(y-t))

include ht u hy

theorem local_trace (U : r.gaugeConfig) :
    ((y-t)*t)*(∑ j : Slot r.geometry.n, rowEnergy r t j U) ≤
      2*(density r y U - density r t U) := by
  by_cases e : gaugeDensity r.beta U = 0
  · simp [rowEnergy,density,e]
  have p := ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta U e
  have a : Active r.beta U t := ⟨e,ht,u.le.trans hy⟩
  have b := mul_le_mul_of_nonneg_left (trace_charge a u.le (p t ht a.2.2).le (p y (ht.trans u) hy).le)
    (gauge_density_nonnegative r.beta U)
  simp only [rowEnergy,density,mul_assoc (gaugeDensity _ _),← Finset.mul_sum]
  rw [← Finset.mul_sum] at b
  linarith only [b]

theorem trace_bill :
    ((y-t)*t)*(∑ j : Slot r.geometry.n, ledger r t j) ≤
      2*(SeaZero.volume r y - SeaZero.volume r t) := by
  have I := fun j (_ : j ∈ (Finset.univ : Finset (Slot r.geometry.n))) =>
    row_integrable r ht (u.le.trans hy) j
  have d := integral_mono
    ((integrable_finset_sum _ I).const_mul ((y-t)*t))
    (((integrable_all r y).sub (integrable_all r t)).const_mul 2) (local_trace r ht u hy)
  simp only [Pi.sub_apply] at d
  rw [integral_const_mul,integral_const_mul, integral_sub (integrable_all r y)
    (integrable_all r t),integral_finset_sum _ I,divisor_all,divisor_all] at d
  exact d

theorem row_bill (j : Slot r.geometry.n) :
    ledger r t j ≤ capacity r t y := by
  have q := trace_bill r ht u hy
  have e : ∑ k : Slot r.geometry.n, ledger r t k =
      (Fintype.card (Slot r.geometry.n) : ℝ) * ledger r t j := by
    rw [Finset.sum_congr rfl (fun k _ => row_identical r ht (u.le.trans hy) k j),
      Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
  rw [e,slots_count] at q
  have h := sub_pos.mpr u
  have np : (0:ℝ) < r.geometry.n := by exact_mod_cast (NeZero.pos r.geometry.n)
  rw [capacity,le_div_iff₀ (by positivity)]
  linarith only [q]

#print axioms XuGap.SeaLocal.capacity
#print axioms XuGap.SeaLocal.local_trace
#print axioms XuGap.SeaLocal.trace_bill
#print axioms XuGap.SeaLocal.row_bill

end XuGap.SeaLocal
