import XuGap.OriginalU06RNTestNorm851
import XuGap.ActualCommonRNOriginalWardNorm
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology Finset
open scoped SchwartzMap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M N:OriginalU06HeatFamily851 S)
 (Q:ActualRNDiagonalRegister S.resolution)

def originalU06RNTestBudget851 (f:SpaceTest) (r j:ℕ):ℝ :=
  originalU06ExplicitTestConstant851 M f (r+M.degree)*2^M.degree*(1+(j:ℝ))^(r+M.degree)

theorem originalU06RNChargeColumnDiff851 (f g:SpaceTest) (j k:ℕ):
   ‖Q.col k*S.resolution.band k*((originalU06RNFullRegister851 M f).cols j-
      (originalU06RNFullRegister851 M g).cols j)‖≤
     (Q.K*originalU06RNTestBudget851 M (f-g) (Q.m+2) j)*(1/(1+(k:ℝ))^2) := by
  let A:=(originalU06RNFullRegister851 M f).cols j-(originalU06RNFullRegister851 M g).cols j
  let C:=originalU06RNTestBudget851 M (f-g) (Q.m+2) j
  change ‖Q.col k*S.resolution.band k*A‖≤(Q.K*C)*(1/(1+(k:ℝ))^2)
  have h1:‖S.resolution.band k*A‖≤C/(1+(k:ℝ))^(Q.m+2):=by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact originalU06RNColumn_weightDiff851 M f g _ j k
  rw [mul_assoc]
  refine (norm_mul_le _ _).trans ((mul_le_mul (Q.bound k) h1 (norm_nonneg _) (mul_nonneg Q.nonneg (by positivity))).trans_eq ?_)
  rw [pow_add]
  field_simp
  ring

def originalU06RNTestWard851 (f:SpaceTest) (b:Bool) (j n:ℕ):H→L[ℂ]H :=
  (∑ k∈range n,Q.col k*S.resolution.band k*(originalU06RNFullRegister851 M f).cols j)-
   actualRNFieldParityScalar b•((originalU06RNFullRegister851 M f).cols j*Q.col j)-
   (originalU06RNFullRegister851 N f).cols j

theorem originalU06RNWardTestDiff851 (f g:SpaceTest) (b:Bool) (j n:ℕ):
    ‖originalU06RNTestWard851 M N Q f b j n-originalU06RNTestWard851 M N Q g b j n‖≤
     2*(Q.K*originalU06RNTestBudget851 M (f-g) (Q.m+2) j)+
     2*originalU06RNTestBudget851 M (f-g) 2 j*‖Q.col j‖+
     2*originalU06RNTestBudget851 N (f-g) 2 j := by
  let A:=(originalU06RNFullRegister851 M f).cols j-(originalU06RNFullRegister851 M g).cols j
  let B:=(originalU06RNFullRegister851 N f).cols j-(originalU06RNFullRegister851 N g).cols j
  have he:originalU06RNTestWard851 M N Q f b j n-originalU06RNTestWard851 M N Q g b j n=
      (∑ k∈range n,Q.col k*S.resolution.band k*A)-actualRNFieldParityScalar b•(A*Q.col j)-B := by
    unfold originalU06RNTestWard851 A B
    simp only [mul_sub,sub_mul,smul_sub,Finset.sum_sub_distrib]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _=>originalU06RNChargeColumnDiff851 M Q f g j k).trans ?_)
    exact band_series (mul_nonneg Q.nonneg (by unfold originalU06RNTestBudget851;have h:=originalU06ExplicitTestConstant_nonneg851 M (f-g) (Q.m+2+M.degree);positivity)) n
  · have hsign:‖actualRNFieldParityScalar b•(A*Q.col j)‖=‖A*Q.col j‖:=by cases b <;> simp [actualRNFieldParityScalar]
    rw [hsign]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (originalU06RNColumnNormDiff851 M f g j) (norm_nonneg _))
  · exact originalU06RNColumnNormDiff851 N f g j

#print axioms originalU06RNChargeColumnDiff851
#print axioms originalU06RNWardTestDiff851
end
end XuGap.NativeSchwartz
