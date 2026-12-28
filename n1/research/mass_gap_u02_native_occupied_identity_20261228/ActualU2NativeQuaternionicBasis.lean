import XuGap.ActualU2QuaternionicBasis
import XuGap.ActualU2QuaternionicProjection
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2NativeQuaternionicBasis
noncomputable section
open scoped Matrix BigOperators InnerProductSpace
open ActualFiniteSU2OverlapU01 ActualU2SpinReality ActualU2JDet ActualU2GWAlgebra
open ActualU2SectorProjection ActualU2QuaternionicProjection ActualU2QuaternionicBasis
variable {n:ℕ} [NeZero n]
abbrev Euc (n:ℕ):=EuclideanSpace ℂ (Slot n)
def cvec (x:Euc n):Euc n := (WithLp.equiv 2 (Slot n→ℂ)).symm (fun i=>star (x i))
def nativeAntiunitary (x:Euc n):Euc n:=Matrix.toEuclideanLin (J:Op n) (cvec x)
theorem cvec_apply (x:Euc n) (i:Slot n):cvec x i=star (x i) := rfl
theorem cvec_square (x:Euc n):cvec (cvec x)=x := by ext i; simp [cvec_apply]
theorem cvec_neg (x:Euc n):cvec (-x)= -cvec x := by ext i; simp [cvec_apply]
theorem cvec_inner (x y:Euc n):⟪cvec x,cvec y⟫_ℂ=star ⟪x,y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_sum,star_mul,star_star,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  change cvec y i*star (cvec x i)=x i*star (y i)
  rw [cvec_apply,cvec_apply,star_star,mul_comm]
theorem conjugate_matrix_vector (A:Op n) (x:Euc n):
    cvec (Matrix.toEuclideanLin A x)=Matrix.toEuclideanLin (A.map star) (cvec x) := by
  ext i
  rw [cvec_apply]
  change star ((A *ᵥ fun j=>x j) i)=((A.map star) *ᵥ fun j=>cvec x j) i
  simp only [Matrix.mulVec,dotProduct,star_sum,star_mul,Matrix.map_apply,cvec_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _
theorem native_J_star_mul : star (J:Op n)*J=1 := by
  have hstar:star (J:Op n)= -J := by
    rw [Matrix.star_eq_conjTranspose]
    change ((J:Op n).map star)ᵀ=_
    rw [J_real,J_transpose]
  rw [hstar,neg_mul,J_square,neg_neg]
theorem native_antiunitary_square (x:Euc n):nativeAntiunitary (nativeAntiunitary x)= -x := by
  unfold nativeAntiunitary
  rw [conjugate_matrix_vector,J_real,cvec_square]
  ext i
  simp only [Matrix.toEuclideanLin_apply]
  change (J *ᵥ (J *ᵥ fun j=>x j)) i=_
  rw [Matrix.mulVec_mulVec,J_square,Matrix.neg_mulVec,Matrix.one_mulVec]
theorem native_antiunitary_neg (x:Euc n):nativeAntiunitary (-x)= -nativeAntiunitary x := by
  rw [nativeAntiunitary,cvec_neg,map_neg,nativeAntiunitary]
theorem native_antiunitary_inner (x y:Euc n):
    ⟪nativeAntiunitary x,nativeAntiunitary y⟫_ℂ=star ⟪x,y⟫_ℂ := by
  unfold nativeAntiunitary
  rw [←LinearMap.adjoint_inner_right,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hh:Matrix.toEuclideanLin (J:Op n).conjTranspose (Matrix.toEuclideanLin (J:Op n) (cvec y))=cvec y := by
    ext i
    simp only [Matrix.toEuclideanLin_apply]
    change ((star (J:Op n)) *ᵥ (J *ᵥ fun j=>cvec y j)) i=_
    rw [Matrix.mulVec_mulVec,native_J_star_mul,Matrix.one_mulVec]
  rw [hh,cvec_inner]

def occupiedRange (U:Config n):Submodule ℂ (Euc n) := LinearMap.range (Matrix.toEuclideanLin (occupied U))
theorem occupiedRange_invariant (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (x:Euc n)
    (hx:x∈occupiedRange U):nativeAntiunitary x∈occupiedRange U := by
  obtain ⟨v,rfl⟩:=hx
  refine ⟨nativeAntiunitary v,?_⟩
  unfold nativeAntiunitary
  rw [conjugate_matrix_vector]
  ext i
  simp only [Matrix.toEuclideanLin_apply]
  change (occupied U *ᵥ (J *ᵥ fun j=>cvec v j)) i=(J *ᵥ ((occupied U).map star *ᵥ fun j=>cvec v j)) i
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,actual_occupied_quaternionic β U h]
theorem actual_occupied_paired_orthonormal_basis (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0):
    ∃ L:List (Euc n×Euc n),GoodPairs nativeAntiunitary (occupiedRange U) L :=
  quaternionic_basis_exists nativeAntiunitary native_antiunitary_square native_antiunitary_neg native_antiunitary_inner
    (occupiedRange U) (occupiedRange_invariant β U h)
#print axioms cvec_apply
#print axioms cvec_square
#print axioms cvec_neg
#print axioms cvec_inner
#print axioms conjugate_matrix_vector
#print axioms native_J_star_mul
#print axioms native_antiunitary_square
#print axioms native_antiunitary_neg
#print axioms native_antiunitary_inner
#print axioms occupiedRange_invariant
#print axioms actual_occupied_paired_orthonormal_basis
end
end XuGap.ActualU2NativeQuaternionicBasis
