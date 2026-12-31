import HeldChart.Adjugate

/-! Use the three coordinates of the unscaled basis in the physical adjoint matrix. The exponential is a link of the original group. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff

def lie : (Fin 3 → ℝ) →L[ℝ] Mat2 :=
  LinearMap.toContinuousLinearMap {
    toFun x := ∑ i, x i • colorBasis i
    map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
    map_smul' c x := by simp [Finset.smul_sum,smul_smul] }

theorem entries (x : Fin 3 → ℝ) :
    lie x = !![(x 2:ℂ)*Complex.I, (x 0:ℂ)*Complex.I+x 1;
      (x 0:ℂ)*Complex.I-x 1, -(x 2:ℂ)*Complex.I] := by
  change (∑ i, x i • colorBasis i) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ,colorBasis,Complex.real_smul,sub_eq_add_neg]

theorem skew (x : Fin 3 → ℝ) : star (lie x) = -lie x := by
  rw [entries,Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg,add_comm]

theorem special (x : Fin 3 → ℝ) : (exp (lie x)).det = 1 := by
  apply det_exp
  rw [entries,Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def link (x : Fin 3 → ℝ) : SU2 :=
  ⟨⟨exp (lie x), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,← Matrix.star_eq_conjTranspose,skew]
    exact (exp_add_of_commute (Commute.refl (lie x)).neg_right).symm.trans (by rw [add_neg_cancel,exp_zero])⟩,
    special x⟩

theorem link_value (x : Fin 3 → ℝ) : fundamental (link x) = exp (lie x) := rfl

theorem link_zero : link 0 = 1 := by
  apply ActualSU2HaarU01.mat_injective
  change exp (lie 0) = 1
  rw [map_zero,exp_zero]

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.lie
#print axioms XuGap.HeldChart.entries
#print axioms XuGap.HeldChart.skew
#print axioms XuGap.HeldChart.special
#print axioms XuGap.HeldChart.link
#print axioms XuGap.HeldChart.link_value
#print axioms XuGap.HeldChart.link_zero
