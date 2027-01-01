import XuGap.ActualU2GaussianExpWard
namespace XuGap.ActualU2GaussianIntegralRead
noncomputable section
export Step17Source.Occupied.Flat (gaussianIntegralAt gaussian_read_other_degree gaussian_read_valid gaussian_read_invalid gaussian_read_full)

open scoped Matrix BigOperators
open ActualU2ExteriorBerezin ActualU2ExteriorGaussianExpansion ActualU2GaussianExpWard
open XuGap.ActualFiniteSU2OverlapU01
theorem gaussian_integral_top {m:ℕ} (A:Matrix (Fin (2*m)) (Fin (2*m)) ℂ):
    gaussianIntegral A (ExteriorAlgebra.ιMulti ℂ (2*m) (Pi.basisFun ℂ (Fin (2*m))))=1 := by
  change berezin _ (ExteriorAlgebra.ιMulti ℂ (2*m) (Pi.basisFun ℂ (Fin (2*m))) * gaussianExp A m)=1
  unfold gaussianExp
  rw [Finset.mul_sum,map_sum,Finset.sum_eq_single 0]
  · simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul,mul_one,berezin_top]
    have e : (fun i=>Pi.basisFun ℂ (Fin (2*m)) i)=(1:Matrix (Fin (2*m)) (Fin (2*m)) ℂ) := by
      ext i j
      simp [Pi.basisFun_apply,Matrix.one_apply,Pi.single_apply,eq_comm]
    change Matrix.det (fun i=>Pi.basisFun ℂ (Fin (2*m)) i)=1
    rw [e,Matrix.det_one]
  · intro j hj hj0
    rw [mul_smul_comm,map_smul,gaussian_read_other_degree A _ (by omega),smul_zero]
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr (by omega)))
#print axioms gaussian_integral_top

end
end XuGap.ActualU2GaussianIntegralRead
