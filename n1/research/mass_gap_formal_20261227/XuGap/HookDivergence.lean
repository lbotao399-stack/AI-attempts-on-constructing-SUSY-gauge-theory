import XuGap.HookTrace

/-!
# Both divergences of Xu's hook tensor

The subtraction of the metric traces has different effects in the
two slots. In the last slot it leaves exactly the exterior derivative
of w, which kills the bulk part of the dual curl.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem skew_contract (f : HookIdx → HookIdx → M)
    (h : ∀ i j, f i j = -f j i) : ∑ i, ∑ j, f i j = 0 := by
  have e : (∑ i, ∑ j, f i j) = -∑ i, ∑ j, f i j := by
    conv => rhs; rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => h i j)
  have t : (2 : ℝ) • (∑ i, ∑ j, f i j) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp t).resolve_left (by norm_num)

variable (D : TestDerivatives M) (v : HookIdx → M)

theorem TestDerivatives.div_w :
    (∑ j, hookSign j • D.d j (D.w v j)) = 0 := by
  simp only [TestDerivatives.w,map_sum,map_smul,Finset.smul_sum]
  apply skew_contract
  intro j i
  rw [D.skew v i j,map_neg,map_neg,smul_neg,smul_neg,D.swap j i,smul_comm]

theorem TestDerivatives.move_d (k j : HookIdx) :
    (∑ i, hookSign i • D.d i (D.d k (D.curl v i j))) = D.d k (D.w v j) := by
  simp only [TestDerivatives.w,map_sum,map_smul]
  exact Finset.sum_congr rfl (fun i _ => by rw [D.swap i k])

theorem TestDerivatives.first_div (j k : HookIdx) :
    (∑ i, hookSign i • D.d i (D.C v i j k)) = D.d k (D.w v j) := by
  simp only [TestDerivatives.C,map_smul,map_add,map_sub,
    smul_comm (hookSign _) (1/2 : ℝ),smul_add (hookSign _),smul_sub (hookSign _),
    smul_comm (hookSign _) (3 : ℝ)]
  rw [← Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.smul_sum,D.move_d,metric_collapse k (fun i => D.d i (D.w v j))]
  simp_rw [smul_comm (hookSign _) (hookMetric j k)]
  rw [← Finset.smul_sum,D.div_w,smul_zero]
  module

theorem TestDerivatives.wave (i j : HookIdx) :
    (∑ k, hookSign k • D.d k (D.d k (D.curl v i j))) =
      D.d i (D.w v j) - D.d j (D.w v i) := by
  simp_rw [D.closed v i j,map_sub,smul_sub]
  rw [Finset.sum_sub_distrib,D.move_d,D.move_d]

theorem TestDerivatives.last_div (i j : HookIdx) :
    (∑ k, hookSign k • D.d k (D.C v i j k)) =
      D.d i (D.w v j) - D.d j (D.w v i) := by
  simp only [TestDerivatives.C,map_smul,map_add,map_sub,
    smul_comm (hookSign _) (1/2 : ℝ),smul_add (hookSign _),smul_sub (hookSign _),
    smul_comm (hookSign _) (3 : ℝ)]
  simp_rw [hookMetric_comm i,hookMetric_comm j]
  rw [← Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.smul_sum,D.wave,metric_collapse i (fun k => D.d k (D.w v j)),
    metric_collapse j (fun k => D.d k (D.w v i))]
  module

#print axioms XuGap.skew_contract
#print axioms XuGap.TestDerivatives.div_w
#print axioms XuGap.TestDerivatives.move_d
#print axioms XuGap.TestDerivatives.first_div
#print axioms XuGap.TestDerivatives.wave
#print axioms XuGap.TestDerivatives.last_div

end XuGap
