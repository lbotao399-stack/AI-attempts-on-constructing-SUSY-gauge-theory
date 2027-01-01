import ChargeLimit.GDMatrix
import ChargeLimit.GDRatio

/-! Taking the trace closes the inverse translations on the starting mode, also when the two shifts coincide. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {σ : Equiv.Perm K} {X Y Z P T : K → Mat I I}
  {x y a b : ℝ}

omit [DecidableEq I] in
lemma trace_stay (X : K → Mat I I) : (stay X).trace = ∑ k, (X k).trace := by
  simp [Matrix.trace,Fintype.sum_prod_type,stay]

omit [DecidableEq I] in
lemma trace_pair (σ : Equiv.Perm K) (X Y : K → Mat I I) :
    (back σ X * forth σ Y).trace = ∑ k, (X k * Y k).trace := by
  simp [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,back,forth,eq_comm]

def response (σ : Equiv.Perm K) (T X Y Z : K → Mat I I) :=
  relative (stay T) (back σ X) (forth σ Y) (stay Z)

theorem loop (σ : Equiv.Perm K) (h : ∀ k, P k * T k = 1) (X Y Z : K → Mat I I) :
    Mixed (response σ T X Y Z)
      (∑ k, ((P k * Z k).trace - (P k * X k * P (σ k) * Y k).trace).re) := by
  have hr := jacobi (ident h) (back σ X) (forth σ Y) (stay Z)
  rw [Matrix.trace_sub,left,left_back,left_forth,trace_stay,trace_pair,← Finset.sum_sub_distrib,
    Complex.re_sum] at hr
  simp only [Matrix.mul_assoc] at hr ⊢
  exact hr

end ChargeLimit.VectorLoop.FiniteDet
