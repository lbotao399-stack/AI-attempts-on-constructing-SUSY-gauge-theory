import SeaLocal.Integral

/-! Absolute estimates in original units, valid at zero and on the entire closed inner interval. -/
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
variable {x t y : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable (hx : 0 ≤ x) (h : x ≤ t)

include ht hu hx h

theorem integrated_weight : fullWeight r j k x t ≤ ledger r t j := by
  rw [← both_exact r j k ht hu]
  exact integral_mono (weight_integrable r j k ht hu x) (both_integrable r j k ht hu)
    (weight_closed r j k ht hu hx h)

theorem integrated_change {R : ℝ} (hr : 0 < R) :
    fullChange r j k x t ≤
      1/(2*R) * (SeaZero.volume r t - SeaZero.volume r x) +
        (R/2 + (t-x)) * ledger r t j := by
  have a : Integrable (fun U => 1/(2*R) * (density r t U - density r x U)) (linkMeasure r.geometry.n) :=
    ((integrable_all r t).sub (integrable_all r x)).const_mul _
  have b : Integrable (fun U => R/2 * rowEnergy r t j U) (linkMeasure r.geometry.n) :=
    (row_integrable r ht hu j).const_mul _
  have d : Integrable (fun U => (t-x) * both r j k t U) (linkMeasure r.geometry.n) :=
    (both_integrable r j k ht hu).const_mul _
  have ab : Integrable (fun U => 1/(2*R) * (density r t U - density r x U) +
      R/2 * rowEnergy r t j U) (linkMeasure r.geometry.n) := a.add b
  have p := integral_mono (difference_integrable r j k x t) ((a.add b).add d)
    (change_closed r j k ht hu hx h hr)
  simp only [Pi.add_apply] at p
  rw [integral_add ab d,integral_add a b] at p
  simp only [integral_const_mul,integral_sub (integrable_all r t) (integrable_all r x),
    divisor_all,both_exact r j k ht hu] at p
  rw [add_mul _ (t-x),← add_assoc]
  exact p

#print axioms XuGap.SeaLocal.integrated_weight
#print axioms XuGap.SeaLocal.integrated_change

end XuGap.SeaLocal
