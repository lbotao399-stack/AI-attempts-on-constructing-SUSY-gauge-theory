import SeaLocal.Own

/-! Write both costs in the physical period and the exponent of the actual positive probe. -/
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
variable (r : FixedRegulator) (j k : Slot r.geometry.n)
variable {τ K w x : ℝ} (hu : probeMass r τ ≤ 1)
    (hb : Budget r (probeMass r τ) (costAt K w τ))
    (hx : 0 ≤ x) (h : x ≤ probeMass r τ / 2)

def prefactor (K w τ : ℝ) := K * (1 + w * Real.exp (2*τ))

theorem rescale_weight (r : FixedRegulator) (K w τ : ℝ) :
    costAt K w τ / (3/2 * (r.geometry.n:ℝ)^4 * (probeMass r τ)^2) =
    2 * prefactor K w τ / (3*(periodOf r)^4) := by
  unfold prefactor
  convert congrArg (fun x : ℝ => 8*x) (period_formula r K w τ) using 1 <;> dsimp <;> ring

theorem rescale_change (r : FixedRegulator) (K w τ : ℝ) :
    costAt K w τ / (2 * (r.geometry.n:ℝ)^2 * probeMass r τ) =
    prefactor K w τ * Real.exp (-τ) / (2*(periodOf r)^2) := by
  have hn := sites_pos r
  have ha := r.spacing_pos
  have p := Real.exp_pos τ
  rw [prefactor,costAt,periodOf,probeMass,neg_mul,Real.exp_neg,Real.exp_neg,
    show Real.exp (2*τ) = Real.exp τ ^ 2 by rw [two_mul,Real.exp_add,pow_two]]
  field_simp
  ring_nf

theorem prefactor_bound (hK : 0 ≤ K) (hw : w ≤ Real.exp (-2*τ)) :
    prefactor K w τ ≤ 2*K := by
  have e := mul_le_mul_of_nonneg_right hw (Real.exp_pos (2*τ)).le
  rw [← Real.exp_add,show -2*τ+2*τ = 0 by ring,Real.exp_zero] at e
  unfold prefactor
  linarith only [mul_le_mul_of_nonneg_left e hK]

#print axioms XuGap.SeaLocal.prefactor
#print axioms XuGap.SeaLocal.rescale_weight
#print axioms XuGap.SeaLocal.rescale_change
#print axioms XuGap.SeaLocal.prefactor_bound

end XuGap.SeaLocal
