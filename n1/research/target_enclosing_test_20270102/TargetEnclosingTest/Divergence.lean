import TargetEnclosingTest.Tensor

/-! All three Euclidean divergences of (6), on Schwartz tests and not just away from coincident spectator points. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable (V : I4 → Tst)

theorem div_zero : (∑ i, d i (w V i)) = 0 := by
  have z : ∑ i, d i (w V i) = - ∑ i, d i (w V i) := by
    simp only [w,map_sum]
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change d j (d i (curl V i j)) = -(d i (d j (curl V j i)))
    rw [commute j i,skew V i j,map_neg,map_neg]
  have v : (2:ℂ) • (∑ i, d i (w V i)) = 0 := by rw [two_smul,← sub_neg_eq_add,← z,sub_self]
  exact (smul_eq_zero.mp v).resolve_left (by norm_num)

theorem first_div (j k : I4) :
    (∑ i, d i (C V i j k)) = d k (w V j) := by
  have z : (∑ i, d i (d k (curl V i j))) = d k (w V j) := by
    rw [w,map_sum]
    exact Finset.sum_congr rfl fun i _ => commute i k _
  simp only [C,map_smul,map_add,map_sub]
  rw [← Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.smul_sum,z,contract k (fun i => d i (w V j)),
    ← Finset.smul_sum,div_zero,smul_zero]
  module

theorem laplace (i j : I4) :
    (∑ k, d k (d k (curl V i j))) = d i (w V j) - d j (w V i) := by
  simp only [w,map_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bianchi V i j k,map_sub,commute k i,commute k j]

theorem last_div (i j : I4) :
    (∑ k, d k (C V i j k)) = d i (w V j) - d j (w V i) := by
  simp only [C,map_smul,map_add,map_sub]
  rw [← Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.smul_sum,laplace]
  simp only [delta,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  module

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.div_zero
#print axioms TargetEnclosingTest.first_div
#print axioms TargetEnclosingTest.laplace
#print axioms TargetEnclosingTest.last_div
