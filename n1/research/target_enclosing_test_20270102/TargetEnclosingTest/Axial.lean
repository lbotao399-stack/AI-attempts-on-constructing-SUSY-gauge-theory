import TargetEnclosingTest.Orientation
import TargetEnclosingTest.Divergence

/-! The alternating contraction kills the entire twice-differentiated axial test as a Schwartz function. It is valid before any moment is evaluated. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
theorem alternating_hessian {A : I4 → I4 → ℂ}
    (h : ∀ i k, A k i = - A i k) (f : Tst) :
    (∑ i, ∑ k, A i k • d k (d i f)) = 0 := by
  let y := ∑ i, ∑ k, A i k • d k (d i f)
  have z : y = -y := by
    unfold y
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [h i k,neg_smul,commute i k]
  have v : (2:ℂ) • y = 0 := by rw [two_smul,← sub_neg_eq_add,← z,sub_self]
  exact (smul_eq_zero.mp v).resolve_left (by norm_num)

/-- k is the derivative of the axial current and a is the last slot of the hook. -/
def axialTest (T : I4 → I4 → I4 → Tst) (l : I4) : Tst :=
  ∑ i, ∑ j, ∑ k, levi i j k l • d k (∑ a, d a (T i j a))

theorem axial_zero (V : I4 → Tst) (l : I4) : axialTest (C V) l = 0 := by
  simp only [axialTest,last_div,map_sub,smul_sub,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (alternating_hessian (A := fun i k => levi i j k l) (fun i k => swap_first i j k l)
    (w V j)).trans (alternating_hessian (A := fun i k => levi j i k l)
      (fun i k => swap_middle j i k l) (w V j)).symm

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.alternating_hessian
#print axioms TargetEnclosingTest.axialTest
#print axioms TargetEnclosingTest.axial_zero
