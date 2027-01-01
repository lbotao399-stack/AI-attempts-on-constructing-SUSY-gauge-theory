import ChargeLimit.ToneBasis
import ChargeLimit.ToneCos
import ChargeLimit.ToneWard

/-! Longitudinal subtraction directly on the integrated gauge matrix. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.GaugeWave

open LocalResponse (Coarse steps cross spike kernel)
open Screening (probe shape tone mesh mesh_pos phaseOf rootOf)
open Fluctuation (gaugeForm)
variable {N : ℕ+} {i j : Fin 4} {x y cut : Lattice N} {c : SU2 → ℝ} {n : ℕ}
open Screening (cosSite sinSite wilsonCost)
variable {u W : ℝ}

def evaluate (c : SU2 → ℝ) (cut : Lattice N) (i j : Fin 4) :=
  gaugeForm c N (probe i (cosSite cut j)) (probe i (cosSite cut j)) +
  gaugeForm c N (probe i (sinSite cut j)) (probe i (sinSite cut j))

lemma evaluate_eq (c : SU2 → ℝ) (cut : Lattice N) (i j : Fin 4) :
    evaluate c cut i j =
      ∑ x, ∑ y, corr cut j x y * kernel c (strand N i x) (strand N i y) := by
  simp only [evaluate,quadratic,corr,add_mul,Finset.sum_add_distrib]

lemma evaluate_zero (hc : IsCutoff c) (n : 1 < N.val) (cut : Lattice N) (i : Fin 4) :
    evaluate c cut i i = 0 := by
  exact (congrArg₂ (· + ·)
    (longitudinal hc n cut i false (probe i (cosSite cut i)))
    (longitudinal hc n cut i true (probe i (sinSite cut i)))).trans (zero_add _)

theorem ward (hc : IsCutoff c) (n : 1 < N.val) (cut : Lattice N) (i j : Fin 4) :
    evaluate c cut i j =
      ∑ x, ∑ y, (corr cut j x y - corr cut i x y) *
        kernel c (strand N i x) (strand N i y) := by
  rw [← sub_zero (evaluate c cut i j),← evaluate_zero hc n cut i]
  simp only [evaluate_eq,sub_mul,Finset.sum_sub_distrib]

end ChargeLimit.GaugeWave
