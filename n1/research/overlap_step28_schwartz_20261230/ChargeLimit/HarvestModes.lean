import ChargeLimit.HarvestWard
import ChargeLimit.HarvestRow

/-! Longitudinal subtraction of the finite-coupling Hessian, directly on the untruncated torus. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian)
open LocalResponse (Coarse steps cross spike lift)
open Fluctuation (gradient SiteColour perturb grad_tangent rateShift)
open Screening (probe shape mesh mesh_pos cosSite sinSite wilsonCost)
open GaugeWave (strand sep corr)
variable {N : ℕ+} {β C B W t : ℝ} {c : SU2 → ℝ} {i j : Fin 4}
  {P : ℝ → GaugeField N} {A : Tree.Links N} {x y cut : Lattice N}

def evaluate (β : ℝ) (c : SU2 → ℝ) (cut : Lattice N) (i j : Fin 4) :=
  actual β c N (probe i (cosSite cut j)) (probe i (cosSite cut j)) +
  actual β c N (probe i (sinSite cut j)) (probe i (sinSite cut j))

lemma quadratic (β : ℝ) (c : SU2 → ℝ) (i : Fin 4) (f g : Screening.Sites N) :
    actual β c N (probe i f) (probe i g) =
      ∑ x, ∑ y, f x * g y * entry β c (strand N i x) (strand N i y) := by
  rw [GaugeWave.expand,GaugeWave.expand,map_sum]
  simp only [sum_apply,map_smul,map_sum,smul_apply,
    smul_eq_mul,Finset.mul_sum,entry,mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

lemma evaluate_eq (β : ℝ) (c : SU2 → ℝ) (cut : Lattice N) (i j : Fin 4) :
    evaluate β c cut i j =
      ∑ x, ∑ y, corr cut j x y * entry β c (strand N i x) (strand N i y) := by
  simp only [evaluate,quadratic,corr,add_mul,Finset.sum_add_distrib]

namespace Setup
variable (T : Setup c)
include T

theorem ward (hb : 0 < β) (n : 1 < N.val) (cut : Lattice N) (i j : Fin 4) :
    evaluate β c cut i j =
      ∑ x, ∑ y, (corr cut j x y - corr cut i x y) *
        entry β c (strand N i x) (strand N i y) := by
  have hz : evaluate β c cut i i = 0 :=
    (congrArg₂ (· + ·)
      (T.longitudinal hb n cut i false (probe i (cosSite cut i)))
      (T.longitudinal hb n cut i true (probe i (sinSite cut i)))).trans (zero_add _)
  rw [← sub_zero (evaluate β c cut i j),← hz]
  simp only [evaluate_eq,sub_mul,Finset.sum_sub_distrib]

end Setup

end ChargeLimit.BoxLaw
