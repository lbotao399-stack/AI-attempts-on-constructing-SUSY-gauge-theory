import ChargeLimit.NearRay.Blocks

/-! A quadratic volume price for the relative determinant on a complex tube. This does not require invertibility along the ray. -/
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

def ray (cut : Lattice N) (A : Tree.Links N) (z : ℂ) :=
  Relative.ratio cut (ComplexLink.wilson cut A z)

lemma center (cut : Lattice N) (A : Tree.Links N) : ray cut A 0 = 1 := by
  rw [ray,ComplexLink.wilson_zero,Relative.ratio_zero]

lemma diff (h : ‖ComplexLink.wilson cut A z - Relative.core cut‖ ≤ 1/1024) :
    DifferentiableAt ℂ (ray cut A) z := by
  simp only [funext (fun z => show ray cut A z = Bulk.bareDet cut A z /
    (Propagator.flat cut).det from Relative.ratio_eq _ _)]
  exact (Bulk.diff_at h).div_const _

lemma sharp (h : ‖A‖ * ‖z‖ < P.radius)
    (ha : ‖ComplexLink.wilson cut A z - Relative.core cut‖ ≤ 1/1024) :
    ‖ray cut A z‖ ≤ Real.exp (10^20 * (price P A z:ℝ)^2) := by
  have ht := Bulk.slack_bound ha
  have hd := FlatCost.difference (kernel cut h) ⟨ht.1,ht.2⟩
  rw [ray,Relative.ratio,Relative.offset]
  refine (FlatDet.upper_price hd.trace
    (pow_le_pow_left₀ (Schatten.nonneg _) hd.relative 2)).trans (Real.exp_le_exp.mpr ?_)
  simp only [scaled,NNReal.coe_mul,NNReal.coe_ofNat]
  linarith only [sq_nonneg (price P A z:ℝ)]

end ChargeLimit.NearRay
