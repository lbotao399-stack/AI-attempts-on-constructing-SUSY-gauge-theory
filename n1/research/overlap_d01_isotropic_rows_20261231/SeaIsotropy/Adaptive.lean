import SeaIsotropy.Domination

/-! An unrestricted right test and a height-dependent left input. Only the sum of its projected energies enters. -/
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
variable (r : FixedRegulator) (t : ℝ) (U : r.gaugeConfig)
variable (g : ℝ → Row r.geometry.n) (p : Choice U t)

def adaptive :=
  ∑ c ∈ spectrumRows U, ‖value r (g c) (p.right c) U (p.hi c) c -
    value r (g c) (p.right c) U (p.lo c) c‖

def bill :=
  ∑ c ∈ spectrumRows U, density r t U * speed U t (dual (g c)) c ^ 2

def common (r : FixedRegulator) (t R : ℝ) (H : r.gaugeConfig → ℝ) (U : r.gaugeConfig) :=
  1/(2*R) * (density r t U - density r 0 U) + R/2 * H U

theorem adaptive_nn : 0 ≤ adaptive r t U g p :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem adaptive_le (ht : 0 < t) (hu : t ≤ 1)
    {H : r.gaugeConfig → ℝ} (E : bill r t U g ≤ H U) {R : ℝ} (hr : 0 < R) :
    adaptive r t U g p ≤ common r t R H U := by
  have d := sub_nonneg.mpr (baseline r U ht hu)
  have b := density_nn r U ht hu
  apply le_trans (Finset.sum_le_sum (s:=spectrumRows U) (fun c hc =>
    split_cost (mul_nonneg d (sq_nonneg _)) (mul_nonneg b (sq_nonneg _)) hr
      (closed_chord r (g c) (p.right c) U ht hu (p.left_mem c hc) (p.right_mem c hc) hc)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,common]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right d p.size)
    (by positivity)) (mul_le_mul_of_nonneg_left E (by positivity))

#print axioms XuGap.SeaIsotropy.adaptive
#print axioms XuGap.SeaIsotropy.bill
#print axioms XuGap.SeaIsotropy.common
#print axioms XuGap.SeaIsotropy.adaptive_nn
#print axioms XuGap.SeaIsotropy.adaptive_le

end XuGap.SeaIsotropy
