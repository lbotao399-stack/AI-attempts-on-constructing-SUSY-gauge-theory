import SeaFour.Sea

/-! Cauchy on a product, with a joint budget for the right legs. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaMeasured
open scoped Finset

theorem rectangle (S T : Finset ℝ) (u v : ℝ → ℝ) (w : ℝ → ℝ → ℝ) :
    (∑ c ∈ S, ∑ d ∈ T, u c * v d * w c d)^2 ≤
      ((∑ c ∈ S, u c ^ 2) * ∑ d ∈ T, v d ^ 2) * ∑ c ∈ S, ∑ d ∈ T, w c d ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ T) (fun p => u p.1 * v p.2)
    (fun p => w p.1 p.2)
  simpa only [Finset.sum_product,mul_pow,← Finset.mul_sum,← Finset.sum_mul] using h

theorem rectangle_price {u v d z D P Q κ : ℝ}
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hD : 0 ≤ D)
    (p : d*u ≤ 2*P) (q : d*v ≤ 2*Q) (k : 0 < κ)
    (l : z^2 ≤ u*v*D^2) :
    d * z ≤ D * ((1/κ)*P+κ*Q) := by
  have h : (d*z)^2 ≤ (2*P*D) * (2*Q*D) := by
    calc
      _ ≤ d^2 * (u*v*D^2) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left l (sq_nonneg _)
      _ = (d*u*D) * (d*v*D) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right p hD) (mul_le_mul_of_nonneg_right q hD)
        (mul_nonneg (mul_nonneg hd hv) hD) (mul_nonneg ((mul_nonneg hd hu).trans p) hD)
  apply (split_cost (mul_nonneg ((mul_nonneg hd hu).trans p) hD)
    (mul_nonneg ((mul_nonneg hd hv).trans q) hD) k h).trans
  exact le_of_eq (by rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]; rw [mul_inv]; ring)

#print axioms XuGap.SeaFour.rectangle
#print axioms XuGap.SeaFour.rectangle_price

end XuGap.SeaFour
