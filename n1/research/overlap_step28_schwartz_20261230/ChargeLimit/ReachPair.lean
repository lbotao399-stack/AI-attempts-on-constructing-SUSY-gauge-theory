import ChargeLimit.ReachTrace

/-! Exponential decay of the mixed logarithmic determinant trace on the original optimizing velocities. -/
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

lemma bubble (g : Core q K) (m : Bound M) (hm : 0 < M)
    (a : Damped q K x X) (b : Damped q K y Y)
    (hp : 0 ≤ p) (hp' : p < 1) (e : q = p^2) :
    |(single X * single Y).trace| ≤ (slope q K M)^2 * (total p 0)^2 * p ^ steps x y := by
  refine (TraceBound.trace_product _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, (slope q K M)^2 * p ^ steps x y *
        (p ^ steps x (idx N i) * p ^ steps y (idx N j)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        bubble_entry g m hm a b hp hp' e i j
    _ = (slope q K M)^2 * p ^ steps x y *
        (∑ i, ∑ j, p ^ steps x (idx N i) * p ^ steps y (idx N j)) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_left (rows hp hp' x y (idx N)) (by positivity)).trans_eq (by ring)

def factor (p q K M : ℝ) :=
  slope q K M * K * total p 0 + (slope q K M)^2 * (total p 0)^2

theorem pair_bound (g : Core q K) (m : Bound M) (hm : 0 < M)
    (hp : 0 ≤ p) (hp' : p < 1) (e : q = p^2) (a b : Coarse N) :
    |pair (lift a) (lift b)| ≤ factor p q K M * p ^ steps (cross N a) (cross N b) := by
  rw [pair,factor,add_mul]
  exact (abs_sub _ _).trans (add_le_add
    (contact g m hm (g.pulse a) (g.pulse b) hp hp' e)
    (bubble g m hm (g.pulse a) (g.pulse b) hp hp' e))

end ChargeLimit.LocalResponse
