import ChargeLimit.ReachIdentity
import ChargeLimit.ReachPair

/-! Simultaneous off-diagonal bounds with constants independent of every cutoff and period. -/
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
open Chart (hessian action)
open Fluctuation (gaugeForm)

lemma independent (c d : SU2 → ℝ) (N : ℕ+) :
    action (N:=N) c 0 = action (N:=N) d 0 := by
  funext X
  simp [action,Chart.window,Chart.atom]

theorem uniform : ∃ p M : ℝ, 0 < p ∧ p < 1 ∧ 0 < M ∧
    ∀ {N : ℕ+} (a b : Coarse N),
    |pair (lift a) (lift b)| ≤ M * p ^ steps (cross N a) (cross N b) ∧
    ∀ c : SU2 → ℝ, |hessian (action c 0) 0 (lift a) (lift b)| ≤
      M * p ^ steps (cross N a) (cross N b) := by
  obtain ⟨q,K,g⟩ := exists_core
  obtain ⟨M,hm,m⟩ := FreeHessian.uniform
  obtain ⟨d,hd⟩ := Paper.smooth_cutoff
  obtain ⟨L⟩ := Chart.bounds hd
  let p := Real.sqrt q
  have hp : 0 < p := Real.sqrt_pos.mpr g.pos
  have ht : p < 1 := by
    apply (Real.sqrt_lt' zero_lt_one).mpr
    simpa using g.lt
  have he : q = p^2 := (Real.sq_sqrt g.pos.le).symm
  let D := factor p q K M
  let E := scale L q K
  refine ⟨p,1+|D|+|E|,hp,ht,by positivity,?_⟩
  intro N a b
  constructor
  · exact (pair_bound g m hm hp.le ht he a b).trans
      (mul_le_mul_of_nonneg_right (show D ≤ 1+|D|+|E| by linarith [le_abs_self D,abs_nonneg E])
        (by positivity))
  intro c
  rw [independent c d]
  exact (classical L g hp.le ht he a b).trans
    (mul_le_mul_of_nonneg_right (show E ≤ 1+|D|+|E| by linarith [le_abs_self E,abs_nonneg D])
      (by positivity))

end ChargeLimit.LocalResponse
