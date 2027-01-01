import SeaIsotropy.Scalar

/-! No length, sparsity, chirality or phase restriction on a row chosen before sampling. -/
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
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {j k : Slot s.reference.geometry.n}

theorem gram_norm {n : ℕ} (f : Row n) :
    (f ⬝ᵥ star f) = ((‖col f‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.norm_sq_eq_of_L2,Complex.ofReal_sum,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  change f i * star (f i) = ((‖f i‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

include hs in
theorem fixed_price (k : Slot s.reference.geometry.n) (f : Row s.reference.geometry.n) :
    budget s (fun _ => f) = ‖col f‖ ^ 2 * budget s (readRow s k) := by
  rw [← diagonal hs (f:=fun _ => f) continuous_const,scalar_form hs k,
    gram_norm,Complex.re_ofReal_mul,Complex.ofReal_re]

include hs in
theorem fixed_bound (k : Slot s.reference.geometry.n) (f : Row s.reference.geometry.n)
    (h : ‖col f‖ ≤ 1) :
    budget s (fun _ => f) ≤ budget s (readRow s k) := by
  rw [fixed_price hs k]
  exact mul_le_of_le_one_left (budget_nonneg hs (readRow s k))
    (by nlinarith [norm_nonneg (col f)])

#print axioms XuGap.SeaIsotropy.gram_norm
#print axioms XuGap.SeaIsotropy.fixed_price
#print axioms XuGap.SeaIsotropy.fixed_bound

end XuGap.SeaIsotropy
