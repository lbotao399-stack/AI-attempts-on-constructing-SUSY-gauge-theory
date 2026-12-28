import XuGap.ActualU2GaussianExpWard
import XuGap.ActualU2GaussianProductRead
import XuGap.ActualU2SourceRank
namespace XuGap.ActualU2GaussianIntegralRead
noncomputable section
open scoped Matrix BigOperators
open ActualU2ExteriorBerezin ActualU2BerezinAnnihilation ActualU2ExteriorGaussianExpansion
open ActualU2GaussianDifferential ActualU2GaussianExpWard ActualU2GaussianProductRead ActualFiniteSU2OverlapU01 ActualU2SourceRank
def gaussianIntegralAt {N:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (m:ℕ):Ext N→ₗ[ℂ]ℂ :=
    (berezin N).comp (LinearMap.mulRight ℂ (gaussianExp A m))
theorem gaussian_read_other_degree {N k r:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (f:Fin k→Vec N) (h:k+r*2≠N) :
    berezin N (ExteriorAlgebra.ιMulti ℂ k f*gaussianQ A^r)=0 := by
  rw [gaussianQ,smul_pow,mul_smul_comm,map_smul,quadratic_power_expand,Finset.mul_sum,map_sum]
  have hz : ∀ g:Fin r→Fin N×Fin N,
      berezin N (ExteriorAlgebra.ιMulti ℂ k f*ExteriorAlgebra.ιMulti ℂ (r*2) (fun j=>basisV (choicePair g j)))=0 := by
    intro g
    rw [←exterior_concat,berezin_other_degree _ _ h]
  simp [mul_smul_comm,map_smul,hz]
theorem gaussian_read_valid (k r m:ℕ) (hr:r≤m) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ)
    (f:Fin k→Vec (k+r*2)):
    gaussianIntegralAt A m (ExteriorAlgebra.ιMulti ℂ k f)=orderedWord (k+r*2) k A f := by
  change berezin _ (ExteriorAlgebra.ιMulti ℂ k f*gaussianExp A m)=_
  unfold gaussianExp
  rw [Finset.mul_sum,map_sum,Finset.sum_eq_single r]
  · rw [ordered_word_gaussian_product]
    rw [gaussianQ,smul_pow,mul_smul_comm,mul_smul_comm,smul_smul]
    congr 1
    congr 1
    rw [div_eq_mul_inv,one_mul,inv_pow,mul_inv]
    ring
  · intro j hj hjr
    rw [mul_smul_comm,map_smul,gaussian_read_other_degree A f (by omega),smul_zero]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))
theorem gaussian_read_invalid {N k m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (f:Fin k→Vec N)
    (h:¬(k≤N ∧ (N-k)%2=0)):
    gaussianIntegralAt A m (ExteriorAlgebra.ιMulti ℂ k f)=orderedWord N k A f := by
  rw [source_word_invalid N k A f h]
  change berezin _ (ExteriorAlgebra.ιMulti ℂ k f*gaussianExp A m)=0
  unfold gaussianExp
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [mul_smul_comm,map_smul,gaussian_read_other_degree A f (by omega),smul_zero]
theorem gaussian_integral_top {m:ℕ} (A:Matrix (Fin (2*m)) (Fin (2*m)) ℂ):
    gaussianIntegral A (ExteriorAlgebra.ιMulti ℂ (2*m) (Pi.basisFun ℂ (Fin (2*m))))=1 := by
  have h:=gaussian_read_valid (2*m) 0 m (by omega) A (Pi.basisFun ℂ (Fin (2*m)))
  change gaussianIntegralAt A m (ExteriorAlgebra.ιMulti ℂ (2*m) (Pi.basisFun ℂ (Fin (2*m))))=
    orderedWord (2*m) (2*m) A (Pi.basisFun ℂ (Fin (2*m))) at h
  rw [full_saturation_determinant] at h
  have he : (fun i=>Pi.basisFun ℂ (Fin (2*m)) i)=(1:Matrix (Fin (2*m)) (Fin (2*m)) ℂ) := by
    ext i j
    simp [Pi.basisFun_apply,Matrix.one_apply,Pi.single_apply,eq_comm]
  have hp : Matrix.det ((Pi.basisFun ℂ (Fin (2*m))):Fin (2*m)→Fin (2*m)→ℂ)=1 := by
    change Matrix.det (fun j=>Pi.basisFun ℂ (Fin (2*m)) j)=1
    rw [he,Matrix.det_one]
  rw [hp] at h
  exact h
#print axioms gaussian_read_other_degree
#print axioms gaussian_read_valid
#print axioms gaussian_read_invalid
#print axioms gaussian_integral_top
end
end XuGap.ActualU2GaussianIntegralRead
