import ChargeLimit.Bulk.Core

/-! The binomial continuation remains contractive without imposing self-adjointness off the real slice. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Matrix
open VectorLoop.FiniteDet (slot)
open VectorLoop.WindowBound (slot_bound)
open ComplexLink (Patch block)
open Chart.Coordinates (vector vector_bound)
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ}
  {P : Patch} {u r : ℝ} {F G H : FieldOp N}
open YM.CF
attribute [local instance] YM.CF.opCStarAlgebra

lemma slack_bound (h : ‖H - Relative.core cut‖ ≤ 1/1024) :
    ‖H‖ ≤ 17 ∧ ‖slack H‖ ≤ Tail.rate := by
  have hs : Safe (Relative.core cut) := Tail.safe cut trivial_regular
  have hc := hs.bound
  have hn : ‖H‖ ≤ 17 := by
    linarith only [h,hc,norm_le_norm_sub_add H (Relative.core cut)]
  have hh := Tail.sub_prod H (Relative.core cut) H (Relative.core cut)
  have hd : ‖slack H - slack (Relative.core cut)‖ ≤ (1/256:ℝ) * (1/1024*17 + 16*(1/1024)) := by
    rw [slack,slack,sub_sub_sub_cancel_left,norm_sub_rev,← smul_sub,Tail.scaled (by norm_num),sq,sq]
    exact mul_le_mul_of_nonneg_left (hh.trans (add_le_add
      (mul_le_mul h hn (norm_nonneg _) (by norm_num))
      (mul_le_mul hc h (norm_nonneg _) (by norm_num)))) (by norm_num)
  have hg := hs.good
  unfold rho at hg
  refine ⟨hn,?_⟩
  unfold Tail.rate
  linarith only [hg,hd,norm_le_norm_sub_add (slack H) (slack (Relative.core cut))]

lemma series_norm (h : ‖slack H‖ ≤ Tail.rate) : ‖rsEval H‖ ≤ 1024 := by
  have hg : HasSum (fun k : ℕ => Tail.rate^k) (1024:ℝ) := by
    have hs := hasSum_geometric_of_lt_one Tail.rate_pos.le Tail.rate_lt
    rwa [show (1-Tail.rate)⁻¹ = 1024 by norm_num [Tail.rate]] at hs
  refine (rs_sum (h.trans_lt Tail.rate_lt)).norm_le_of_bounded hg fun k => ?_
  rw [rsTerm,norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (SignScalar.c_norm _)).trans ?_
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h _)

end ChargeLimit.Bulk
