import SeaIsotropy.Frame

/-! Every deterministic window is calibrated by its total squared row norm under a single unmodified vacuum. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
variable (r : FixedRegulator) {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)

theorem massSq_nn : 0 ≤ massSq r I F :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

include ht in
theorem aggregate_bill {y : ℝ} (u : t < y) (hy : y ≤ 1) :
    (∫ U, aggregate r I F t U ∂linkMeasure r.geometry.n) ≤ massSq r I F * capacity r t y := by
  rw [aggregate_total r I F ht (u.le.trans hy) (0,0,0)]
  exact mul_le_mul_of_nonneg_left (row_bill r ht u hy _) (massSq_nn r I F)

include ht in
theorem fixed_bill {y : ℝ} (u : t < y) (hy : y ≤ 1) (f : Row r.geometry.n)
    (hf : ‖col f‖ ≤ 1) :
    (∫ U, energy r t f U ∂linkMeasure r.geometry.n) ≤ 1 * capacity r t y := by
  rw [integrate_energy r ht (u.le.trans hy) f (0,0,0)]
  have a : 0 ≤ capacity r t y :=
    div_nonneg (sub_nonneg.mpr (volume_order r ht.le u.le hy)) (scaleD_pos r ht u).le
  exact (mul_le_mul_of_nonneg_left (row_bill r ht u hy _) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (col f)]) a)

#print axioms XuGap.SeaIsotropy.massSq_nn
#print axioms XuGap.SeaIsotropy.aggregate_bill
#print axioms XuGap.SeaIsotropy.fixed_bill

end XuGap.SeaIsotropy
