import WilsonCompare.Comparison

/-! The three transverse increments have nonnegative real part and total norm at most six. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

variable {I : Type} [Fintype I] [DecidableEq I]
variable [Nonempty I] (W : WilsonFrame I)

theorem inc_bound (i : Fin 4) : ‖W.inc i‖ ≤ 2 := by
  have k : star (W.inc i-1)*(W.inc i-1) = 1 := by
    rw [star_sub,star_one,sub_mul,mul_sub,mul_one,one_mul,W.self_inc]
    abel
  have h := norm_add_le (W.inc i - 1) 1
  rw [sub_add_cancel,unitary_norm _ k,norm_one] at h
  exact h.trans (by norm_num)

def across (W : WilsonFrame I) (μ : Fin 4) :=
  ∑ j ∈ Finset.univ.erase μ, W.inc j

theorem across_bound (μ : Fin 4) : ‖across W μ‖ ≤ 6 := by
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (fun j _ => inc_bound W j)).trans ?_
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ μ),Finset.card_univ,
    Fintype.card_fin]
  norm_num

theorem across_star (μ : Fin 4) :
    star (across W μ)*W.chir = W.chir*across W μ := by
  simp only [across,star_sum,Matrix.sum_mul,Matrix.mul_sum,W.star_inc_mul_chir]

theorem across_identity (μ : Fin 4) :
    star (across W μ) + across W μ =
      ∑ i ∈ Finset.univ.erase μ, star (W.inc i)*W.inc i := by
  simp only [W.self_inc,across,star_sum,Finset.sum_add_distrib]

end SplitIndex

#print axioms SplitIndex.inc_bound
#print axioms SplitIndex.across_bound
#print axioms SplitIndex.across_star
#print axioms SplitIndex.across_identity
