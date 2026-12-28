import XuGap.ActualNativeSignSchur
import XuGap.ActualMagneticGraphBound
namespace XuGap.ActualNativeTwoComparison
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualNativeSignSchur XuGap.ActualMagneticGraphBound
variable {I:Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The genuine finite Schur norm of a two-step matrix comparison. -/
theorem two_comparison_energy (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (A H B:Matrix I I ℂ) (d e:ℝ) (hd:0≤d) (he:0≤e)
    (hAr:rowBound w (A-H) d) (hAc:colBound w (A-H) d)
    (hEr:rowBound w (H-B) e) (hEc:colBound w (H-B) e) (v:I→ℂ):
    ∑ i,‖(A-B).mulVec v i‖^2≤(d+e)^2*∑ i,‖v i‖^2:=by
  have hw0 (i j:I):0≤w i j:=zero_le_one.trans (hw i j)
  have hs:A-H+(H-B)=A-B:=by abel
  have hr:rowBound w (A-B) (d+e):=hs ▸ row_add w hw0 _ _ _ _ hAr hEr
  have hc:colBound w (A-B) (d+e):=by
    intro j
    calc
      _=∑ i,w i j*‖((A-H)+(H-B)) i j‖:=by rw [hs]
      _≤∑ i,w i j*(‖(A-H) i j‖+‖(H-B) i j‖):=by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (hw0 i j)
        rw [Matrix.add_apply]
        exact norm_add_le _ _
      _≤d+e:=by simp_rw [mul_add,Finset.sum_add_distrib];exact add_le_add (hAc j) (hEc j)
  exact weighted_matrix_schur_energy _ w hw v _ (by positivity) hr hc

end
end XuGap.ActualNativeTwoComparison
#print axioms XuGap.ActualNativeTwoComparison.two_comparison_energy
