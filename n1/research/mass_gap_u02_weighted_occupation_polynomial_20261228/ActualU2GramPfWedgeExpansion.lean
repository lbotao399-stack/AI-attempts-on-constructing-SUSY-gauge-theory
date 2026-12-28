import XuGap.ActualU2QuaternionicGramPf
import XuGap.ActualU2QuaternionicRowDilation
import XuGap.ActualU2GaussianIntegralRead
import XuGap.ActualU2ExteriorContactProduct
namespace XuGap.ActualU2GramPfWedgeExpansion
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open CliffordAlgebra
open ActualU2PairPfStandard ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicGramPf ActualU2QuaternionicRowDilation
open ActualU2ExteriorBerezin ActualU2ExteriorGaussianExpansion ActualU2GaussianDifferential ActualU2GaussianIntegralRead
open ActualU2ExteriorContactProduct
variable {r s:ℕ}
def weightedPairs (t:Fin s→ℂ):QMat s:=Matrix.diagonal (fun i=>t i.1)
def gramWeighted (W:QRows s r) (t:Fin s→ℂ):QMat r:=Wᴴ*weightedPairs t*W
def columnPair (W:QRows s r) (a:Fin s) (b:Fin 2):Fin (r*2)→ℂ :=
  fun i=>star (W (a,b) (finProdFinEquiv.symm i))
def outerSkew {N:ℕ} (u v:Fin N→ℂ):Matrix (Fin N) (Fin N) ℂ :=
  fun i j=>u i*v j-v i*u j
theorem gaussianQ_outer {N:ℕ} (u v:Fin N→ℂ):
    gaussianQ (outerSkew u v)=ExteriorAlgebra.ι ℂ u*ExteriorAlgebra.ι ℂ v := by
  have h (x y:Fin N→ℂ):ExteriorAlgebra.ι ℂ x*ExteriorAlgebra.ι ℂ y=
      ∑ i:Fin N×Fin N,(x i.1*y i.2) • (letter i.1*letter i.2) := by
    rw [←basisV_expand x,←basisV_expand y,map_sum,map_sum,Finset.sum_mul]
    simp only [map_smul,smul_mul_assoc,Finset.mul_sum,mul_smul_comm,smul_smul]
    rw [Fintype.sum_prod_type]
    simp only [basisV_expand]
    simp [letter,mul_comm]
  unfold gaussianQ quadraticSum
  simp only [outerSkew,sub_smul,Finset.sum_sub_distrib]
  rw [←h,←h]
  have hh:ExteriorAlgebra.ι ℂ v*ExteriorAlgebra.ι ℂ u= -(ExteriorAlgebra.ι ℂ u*ExteriorAlgebra.ι ℂ v) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  rw [hh,sub_neg_eq_add,←two_smul ℂ,smul_smul]
  norm_num
theorem gaussianQ_sum {N K:ℕ} (t:Fin K→ℂ) (A:Fin K→Matrix (Fin N) (Fin N) ℂ):
    gaussianQ (∑ i,t i • A i)=∑ i,t i • gaussianQ (A i) := by
  unfold gaussianQ quadraticSum
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_smul,smul_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring
theorem rect_quaternion_relation (W:QRows s r) (h:qRect W=W):
    W*Jstd r=Jstd s*W.map star := by
  calc
    _ = qRect W*Jstd r := by rw [h]
    _ = _ := by unfold qRect; rw [Matrix.mul_assoc _ (Jstd r)ᴴ (Jstd r),Jstd_unitary_left,Matrix.mul_one]
theorem weighted_gram_skew_expansion (W:QRows s r) (h:qRect W=W) (t:Fin s→ℂ):
    Matrix.reindex (finProdFinEquiv (m:=r) (n:=2)) (finProdFinEquiv (m:=r) (n:=2)) (gramWeighted W t*Jstd r)=
      ∑ a,t a • outerSkew (columnPair W a 0) (columnPair W a 1) := by
  unfold gramWeighted
  rw [Matrix.mul_assoc _ W (Jstd r),rect_quaternion_relation W h]
  ext i j
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,outerSkew,columnPair]
  rw [Fintype.sum_prod_type]
  -- rectangular diagonal and Jstd multiplication evaluated exactly below
  simp [weightedPairs,Jstd,pairMatrix,Matrix.diagonal_apply,Fintype.sum_prod_type,Fin.sum_univ_two,ite_mul,mul_ite]
  apply Finset.sum_congr rfl
  intro a _
  ring
theorem weighted_gram_gaussianQ (W:QRows s r) (h:qRect W=W) (t:Fin s→ℂ):
    gaussianQ (Matrix.reindex (finProdFinEquiv (m:=r) (n:=2)) (finProdFinEquiv (m:=r) (n:=2)) (gramWeighted W t*Jstd r))=
      ∑ a,t a • (ExteriorAlgebra.ι ℂ (columnPair W a 0)*ExteriorAlgebra.ι ℂ (columnPair W a 1)) := by
  rw [weighted_gram_skew_expansion W h,gaussianQ_sum]
  simp only [gaussianQ_outer]
#print axioms gaussianQ_outer
#print axioms gaussianQ_sum
#print axioms rect_quaternion_relation
#print axioms weighted_gram_skew_expansion
#print axioms weighted_gram_gaussianQ
end
end XuGap.ActualU2GramPfWedgeExpansion
