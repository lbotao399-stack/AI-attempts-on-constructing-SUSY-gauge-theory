import XuGap.ActualU2ExteriorGaussianExpansion
import XuGap.ActualU2ExteriorDerivation
namespace XuGap.ActualU2GaussianDifferential
noncomputable section
open scoped Matrix BigOperators
open CliffordAlgebra ExteriorAlgebra ActualU2ExteriorBerezin ActualU2BerezinAnnihilation
open ActualU2ExteriorCAR ActualU2ExteriorGaussianExpansion ActualU2ExteriorDerivation
variable {N:ℕ}
def gaussianQ (A:Matrix (Fin N) (Fin N) ℂ):Ext N := (1/2:ℂ) • quadraticSum A
theorem ann_pair (i j k:Fin N) :
    annihilation (LinearMap.proj i) (letter j*letter k)=
        (if i=j then letter k else 0)-(if i=k then letter j else 0) := by
  unfold letter
  rw [annihilation_apply,contractLeft_ι_mul,contractLeft_ι]
  simp [basisV,Pi.single_apply,Algebra.algebraMap_eq_smul_one,eq_comm,mul_smul_comm]
theorem ann_gaussianQ (A:Matrix (Fin N) (Fin N) ℂ) (hA:Aᵀ= -A) (i:Fin N) :
    annihilation (LinearMap.proj i) (gaussianQ A)= -(ExteriorAlgebra.ι ℂ (A *ᵥ basisV i)) := by
  have hsk (j:Fin N):A i j= -(A j i) := by
    have h:=congrFun (congrFun hA j) i
    exact h
  unfold gaussianQ quadraticSum
  simp only [map_smul,map_sum,ann_pair,smul_sub,Finset.sum_sub_distrib,smul_ite,smul_zero,Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun a b=>if i=a then A a b • letter b else 0)]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp_rw [hsk,neg_smul]
  rw [Finset.sum_neg_distrib]
  have hv : A *ᵥ basisV i=∑ j,A j i • basisV j := by
    funext j
    simp [Matrix.mulVec,dotProduct,basisV,Pi.single_apply,mul_ite]
  rw [hv,map_sum]
  simp only [map_smul,letter]
  module
theorem gaussianQ_involute (A:Matrix (Fin N) (Fin N) ℂ):
    involute (gaussianQ A)=gaussianQ A := by
  simp [gaussianQ,quadraticSum,letter,map_smul,map_sum,map_mul,involute_ι,neg_mul_neg]
theorem gaussianQ_commute_letter (A:Matrix (Fin N) (Fin N) ℂ) (v:Vec N):
    Commute (gaussianQ A) (ExteriorAlgebra.ι ℂ v) := by
  unfold Commute SemiconjBy
  calc
    _ = involute (gaussianQ A)*ExteriorAlgebra.ι ℂ v := by rw [gaussianQ_involute]
    _ = _ := graded_commute_generator (gaussianQ A) v
theorem ann_gaussian_pow (A:Matrix (Fin N) (Fin N) ℂ) (hA:Aᵀ= -A) (i:Fin N) (r:ℕ):
    annihilation (LinearMap.proj i) (gaussianQ A^(r+1)) =
      -(r+1:ℂ) • (ExteriorAlgebra.ι ℂ (A *ᵥ basisV i) * gaussianQ A^r) := by
  induction r with
  | zero => simp [ann_gaussianQ A hA i]
  | succ r ih =>
    rw [pow_succ',annihilation_apply,contract_product,gaussianQ_involute]
    change annihilation (LinearMap.proj i) (gaussianQ A)*gaussianQ A^(r+1)+
      gaussianQ A*annihilation (LinearMap.proj i) (gaussianQ A^(r+1))=_
    rw [ann_gaussianQ A hA i,ih,neg_mul,mul_smul_comm,←mul_assoc,(gaussianQ_commute_letter A _).eq,mul_assoc,←pow_succ']
    -- scalar arithmetic at fixed common exterior word
    module
#print axioms ann_pair
#print axioms ann_gaussianQ
#print axioms gaussianQ_involute
#print axioms gaussianQ_commute_letter
#print axioms ann_gaussian_pow
end
end XuGap.ActualU2GaussianDifferential
