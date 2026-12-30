import XuGap.WardDefectWeights
import XuGap.WardDefectRetain
import XuGap.WardGramWeight

/-!
# The truncated reference is continuous through all spectral collisions

The unrestricted determinant is sampled at N+1 scaled arguments.
The interpolation is exact and requires no numerical conditioning assumption.
-/

noncomputable section
open scoped BigOperators Matrix
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (p q : ℕ) (b : ℝ)

theorem interpolation (hp : 0 < p) :
    (∑ i : Fin (Fintype.card I+1), weight p q i *
      ‖(smooth A p ((i.val : ℝ)*b)).det‖) = retained A p q b := by
  simp only [expansion, Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [← Finset.sum_mul]
  have h := weight_degree p q hp (Finset.card_le_univ u)
  unfold node at h
  rw [h]
  split <;> simp

theorem retained_continuous {X : Type*} [TopologicalSpace X] {B : X → Matrix I I ℂ}
    (h : Continuous B) (hp : 0 < p) :
    Continuous (fun x => retained (B x) p q b) := by
  simp_rw [← interpolation _ p q b hp]
  apply continuous_finset_sum
  intro i _
  have hc : Continuous (fun x => smooth (B x) p ((i.val : ℝ)*b)) :=
    ((h.matrix_conjTranspose.mul h).pow p).add continuous_const
  exact continuous_const.mul hc.matrix_det.norm

#print axioms XuGap.WardDefect.interpolation
#print axioms XuGap.WardDefect.retained_continuous

end XuGap.WardDefect
