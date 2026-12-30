import SeaChiral.Height

/-! Bilateral energy bound for the two independent synthesized rows. -/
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
variable (r : FixedRegulator) {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable (U : r.gaugeConfig) {t D : ℝ}
variable (ht : 0 < t) (hu : t ≤ 1) {c : ℝ} (hc : c ∈ spectrumRows U)
variable {v w : ι → ℂ} (hv : ∑ i ∈ I, ‖v i‖^2 ≤ 1) (hw : ∑ i ∈ I, ‖w i‖^2 ≤ 1)

theorem zero_nn : 0 ≤ density r 0 U := by
  apply ge_of_tendsto (((density_cont r U).tendsto 0).comp grid_limit)
  filter_upwards [grid_limit.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i hi
  exact density_nn r U (grid_pos i) (le_of_lt hi)

include ht hu hc hv hw

theorem two_rows {y z : ℝ} (hy' : y ≤ density r t U)
    (h : z ^ 2 ≤ (y * component U (dual (synthesis I F w)) c ^ 2) *
      (density r t U * speed U t (dual (synthesis I F v)) c ^ 2)) :
    SeaLocal.weight t c * z ≤ atHeight r I F U t c := by
  have a := density_nn r U ht hu
  have s : SeaLocal.weight t c ^ 2 *
      (y * component U (dual (synthesis I F w)) c ^ 2) ≤ atHeight r I F U t c :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy' (sq_nonneg _))
      (sq_nonneg _)).trans (weighted_row r I F U ht hu hc hw)
  have p : (SeaLocal.weight t c * z)^2 ≤ atHeight r I F U t c ^ 2 := by
    rw [mul_pow,sq (atHeight _ _ _ _ _ _)]
    apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul s (atHeight_bound r I F U ht hu hv c)
      (mul_nonneg a (sq_nonneg _)) (atHeight_nn r I F U ht hu c)
  nlinarith only [p, atHeight_nn r I F U ht hu c]

#print axioms XuGap.SeaChiral.zero_nn
#print axioms XuGap.SeaChiral.two_rows

end XuGap.SeaChiral
