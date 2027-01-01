import ChargeLimit.NearRay.Complex
import ChargeLimit.Bulk.Slice

/-! A disk centered at the actual field. Its Taylor series will interpolate near that field and also reach the trivial one. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open Matrix
open ComplexLink (Patch block)
open FlatCost (Budget scaled)
open Bulk (count)
open Chart.Coordinates (vector vector_bound)
open scoped NNReal
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ} {P : Patch} {r d : ℝ}

def wall (P : Patch) := (10:ℝ)^20 * (P.K * 257)^2

lemma price_le (ha : ‖A‖ ≤ r) (hz : ‖z‖ ≤ 257) (P : Patch) :
    10^20 * (price P A z:ℝ)^2 ≤ wall P * r^2 * count N := by
  have hp := P.pos
  have hr := (norm_nonneg _).trans ha
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul ha hz (norm_nonneg _) hr) hp.le)
    (Real.sqrt_nonneg (count N))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (price P A z).property he 2)
    (by positivity : (0:ℝ) ≤ 10^20)).trans_eq ?_
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity),wall]
  ring

structure Disk where
  radius : ℝ
  pos : 0 < radius
  K : ℝ
  good : 0 < K
  regular : ∀ {N : ℕ+} {A : Tree.Links N}, ‖A‖ ≤ radius →
    ∀ {t : ℝ}, |t| ≤ 1 → Paper.Regular (Tree.lift A t)
  analytic : ∀ {N : ℕ+} (cut : Lattice N) {A : Tree.Links N} {r : ℝ}, ‖A‖ ≤ r → r ≤ radius →
    DiskJet.Region (fun z => ray cut A (1+z)) 1 256 (Real.exp (K * r^2 * count N))

end ChargeLimit.NearRay
