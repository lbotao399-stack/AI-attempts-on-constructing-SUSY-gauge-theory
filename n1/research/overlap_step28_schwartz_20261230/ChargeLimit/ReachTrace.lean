import ChargeLimit.ReachWalk
import ChargeLimit.ReachDouble
import ChargeLimit.ReachAlgebra
import ChargeLimit.VertexTrace

/-! Dimension-free exponential trace estimates after the two intermediate sums. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}
open Haar (Edge straight)
open Chart (seed unit encode)
open FreeHessian (I idx inverse)
variable {D M K : ℝ}
open Force (Face faces visits)
open FreeHessian (touched stars active member readL firstTerm localH probe Bound ray)
variable {i j k : I N} {f : Face N} {X Y Z : Chart.Field N}
variable {a b : Coarse N}

lemma slope_pos (g : Core q K) (hm : 0 < M) : 0 < slope q K M := by
  have := g.pos
  have := g.scale
  unfold slope
  positivity

lemma contact (g : Core q K) (m : Bound M) (hm : 0 < M)
    (a : Damped q K x X) (b : Damped q K y Y)
    (hp : 0 ≤ p) (hp' : p < 1) (e : q = p^2) :
    |(double X Y).trace| ≤ slope q K M * K * total p 0 * p ^ steps x y := by
  have hs := slope_pos g hm
  have hK := g.scale
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, slope q K M * K * (p ^ steps x y * p ^ steps x (idx N i)) :=
      Finset.sum_le_sum fun i _ => (double_bound g m hm a b i).trans
        (mul_le_mul_of_nonneg_left (path_two hp hp' e _ _ _) (by positivity))
    _ ≤ _ := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (row hp hp' x (idx N)) (by positivity)) (by positivity)).trans_eq (by ring)

lemma bubble_entry (g : Core q K) (m : Bound M) (hm : 0 < M)
    (a : Damped q K x X) (b : Damped q K y Y)
    (hp : 0 ≤ p) (hp' : p < 1) (e : q = p^2) (i j : I N) :
    |single X i j| * |single Y j i| ≤ (slope q K M)^2 * p ^ steps x y *
      (p ^ steps x (idx N i) * p ^ steps y (idx N j)) := by
  have hs := slope_pos g hm
  have hq := g.pos
  refine (mul_le_mul (single_bound g m hm a i j) (single_bound g m hm b j i)
    (abs_nonneg _) (by positivity)).trans ?_
  have ht := mul_le_mul_of_nonneg_left (path_three hp hp' e x y (idx N i) (idx N j))
    (sq_nonneg (slope q K M))
  convert! ht using 1 <;> ring

end ChargeLimit.LocalResponse
