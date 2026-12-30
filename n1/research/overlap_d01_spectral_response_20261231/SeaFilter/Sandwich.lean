import SeaFilter.Coefficient

/-! The trace uses the full height projection, including all multiplicities. Its two bounds are uniform in the link configuration. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

def count (U : Config n) (c : ℝ) : ℝ := (Matrix.trace (heightProjection U c)).re

theorem projected_size (U : Config n) (c : ℝ) :
    square (heightProjection U c) = count U c := by
  rw [← product_self,product,height_self,height_idem,count]

theorem count_nonneg (U : Config n) (c : ℝ) : 0 ≤ count U c := by
  rw [← projected_size]
  exact square_nonneg _

theorem count_all (U : Config n) :
    ∑ c ∈ spectrumRows U, count U c = (Fintype.card (Slot n) : ℝ) := by
  unfold count
  rw [← Complex.re_sum,← Matrix.trace_sum,spectral_partition,Matrix.trace_one]
  simp

omit [NeZero n] in
theorem compare_root (d : Slot n → ℝ) (A : Op n) :
    square (diagBand (fun i => Real.sqrt |d i|) * A) =
      ∑ j, ∑ i, |d i| * ‖A i j‖ ^ 2 := by
  simp only [square,diagBand,Matrix.diagonal_mul,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (abs_nonneg _)]

open ActualU1AdmittedPolarityU01

theorem root_bounds (adm : gaugeDensity β U ≠ 0) (A : Op n) :
    1/2 * square A ≤ square (rootH U * A) ∧
      square (rootH U * A) ≤ 57/8 * square A := by
  let hh := actual_wilson_hermitian U
  let V := hh.eigenvectorUnitary.val
  have l : star V * V = 1 := hh.eigenvectorUnitary.property.1
  have r : star (star V) * star V = 1 := by
    rw [star_star]
    exact hh.eigenvectorUnitary.property.2
  have e : rootH U * A =
      V * (diagBand (fun i => Real.sqrt |hh.eigenvalues i|) * (star V * A)) := by
    change V * diagBand (fun i => Real.sqrt |hh.eigenvalues i|) * star V * A = _
    simp only [diagBand,mul_assoc]
  rw [e,square_unitary _ _ l,compare_root,← square_unitary _ A r]
  simp only [square,Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (low_band adm i) (sq_nonneg _)
  · exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (high_band adm i) (sq_nonneg _)

theorem magnitude_bounds (adm : gaugeDensity β U ≠ 0) (c : ℝ) :
    1/2 * count U c ≤ magnitude U c ∧ magnitude U c ≤ 57/8 * count U c := by
  have e := root_bounds adm (heightProjection U c)
  rw [projected_size,← gram_trace,gram_root adm,height_self,height_idem] at e
  exact e

#print axioms XuGap.SeaFilter.count
#print axioms XuGap.SeaFilter.projected_size
#print axioms XuGap.SeaFilter.count_nonneg
#print axioms XuGap.SeaFilter.count_all
#print axioms XuGap.SeaFilter.compare_root
#print axioms XuGap.SeaFilter.root_bounds
#print axioms XuGap.SeaFilter.magnitude_bounds

end XuGap.SeaFilter
