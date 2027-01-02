import ActualPortAuxNativeRightGaussian432
import Mathlib.RingTheory.Nilpotent.Exp

/-! Unequal-cardinality exact finite exterior factorization of a genuine block-diagonal
Gaussian; native nilpotence and actual commuting quadratic forms
justify the finite exponential, not an infinite formal series. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n m:Type*}[Fintype n][LinearOrder n][Fintype m][LinearOrder m][LinearOrder (n⊕m)]

def actualPortAuxFirstLinMixed432:(n→ℂ)→ₗ[ℂ]((n⊕m)→ℂ) where
  toFun v:=Sum.elim v 0
  map_add' v w:=by funext i;cases i <;> simp
  map_smul' c v:=by funext i;cases i <;> simp

def actualPortAuxSecondLinMixed432:(m→ℂ)→ₗ[ℂ]((n⊕m)→ℂ) where
  toFun v:=Sum.elim 0 v
  map_add' v w:=by funext i;cases i <;> simp
  map_smul' c v:=by funext i;cases i <;> simp

def actualPortAuxFirstAlgMixed432:actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 (n⊕m):=
  ExteriorAlgebra.map actualPortAuxFirstLinMixed432
def actualPortAuxSecondAlgMixed432:actualPortGrass432 m→ₐ[ℂ]actualPortGrass432 (n⊕m):=
  ExteriorAlgebra.map actualPortAuxSecondLinMixed432

theorem actualPortAuxFirstGenMixed432(i:n):
    actualPortAuxFirstAlgMixed432 (actualPortGrassGen432 i)=actualPortGrassGen432 (Sum.inl i:n⊕m):=by
  unfold actualPortAuxFirstAlgMixed432 actualPortGrassGen432
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1
  funext j
  cases j <;> simp [actualPortAuxFirstLinMixed432,Pi.single_apply]

theorem actualPortAuxSecondGenMixed432(i:m):
    actualPortAuxSecondAlgMixed432 (actualPortGrassGen432 i)=actualPortGrassGen432 (Sum.inr i:n⊕m):=by
  unfold actualPortAuxSecondAlgMixed432 actualPortGrassGen432
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1
  funext j
  cases j <;> simp [actualPortAuxSecondLinMixed432,Pi.single_apply]

theorem actualPortAuxBlockFormMixed432(A:Op n)(B:Op m):
    actualPortGrassForm432 (fromBlocks A 0 0 B)=
      actualPortAuxFirstAlgMixed432 (actualPortGrassForm432 A)+
      actualPortAuxSecondAlgMixed432 (actualPortGrassForm432 B):=by
  unfold actualPortGrassForm432
  simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
    Matrix.zero_apply,zero_smul,Finset.sum_const_zero,add_zero,zero_add,
    map_smul,map_sum,map_mul,actualPortAuxFirstGenMixed432,actualPortAuxSecondGenMixed432]
  rw [smul_add]

theorem actualPortAuxFormZeroMixed432 {m:Type*}[Fintype m][LinearOrder m]:
    actualPortGrassForm432 (0:Op m)=0:=by simp [actualPortGrassForm432]

theorem actualPortAuxFirstFormMixed432(A:Op n):
    actualPortAuxFirstAlgMixed432 (actualPortGrassForm432 A)=actualPortGrassForm432 (fromBlocks A 0 0 (0:Op m)):=by
  rw [actualPortAuxBlockFormMixed432,actualPortAuxFormZeroMixed432,map_zero,add_zero]

theorem actualPortAuxSecondFormMixed432(B:Op m):
    actualPortAuxSecondAlgMixed432 (actualPortGrassForm432 B)=actualPortGrassForm432 (fromBlocks (0:Op n) 0 0 B):=by
  rw [actualPortAuxBlockFormMixed432,actualPortAuxFormZeroMixed432,map_zero,zero_add]

local instance actualPortAuxRatAlgMixed432 (m:Type*):Algebra ℚ (actualPortGrass432 m):=
  Algebra.compHom _ (algebraMap ℚ ℂ)

theorem actualPortAuxFiniteExpMixed432 {m:Type*}[Fintype m][LinearOrder m]
    (x:actualPortGrass432 m)(k:ℕ)(h:x^k=0):
    IsNilpotent.exp x = ∑ i∈Finset.range k,(i.factorial:ℂ)⁻¹•x^i:=by
  rw [IsNilpotent.exp_eq_sum h]
  apply Finset.sum_congr rfl
  intro i hi
  change ((algebraMap ℚ ℂ ((i.factorial:ℚ)⁻¹)) • x^i)=_
  rw [map_inv₀,map_natCast]

theorem actualPortAuxBlockGaussianProductMixed432(A:Op n)(B:Op m):
    actualPortGrassGaussian432 (fromBlocks A 0 0 B)=
      actualPortAuxFirstAlgMixed432 (actualPortGrassGaussian432 A)*
      actualPortAuxSecondAlgMixed432 (actualPortGrassGaussian432 B):=by
  let a:actualPortGrass432 (n⊕m):=actualPortAuxFirstAlgMixed432 (actualPortGrassForm432 A)
  let b:actualPortGrass432 (n⊕m):=actualPortAuxSecondAlgMixed432 (actualPortGrassForm432 B)
  have ha:a^(Fintype.card n+1)=0:=by
    unfold a
    rw [←map_pow,actualPortAuxFormPowerZero432,map_zero]
  have hb:b^(Fintype.card m+1)=0:=by
    unfold b
    rw [←map_pow,actualPortAuxFormPowerZero432,map_zero]
  have hab:Commute a b:=by
    unfold a
    rw [actualPortAuxFirstFormMixed432]
    exact actualPortGrassFormCommute432 _ _
  have hsum:a+b=actualPortGrassForm432 (fromBlocks A 0 0 B):=
    (actualPortAuxBlockFormMixed432 A B).symm
  have hz:(a+b)^(Fintype.card (n⊕m)+1)=0:=by rw [hsum,actualPortAuxFormPowerZero432]
  have h:=IsNilpotent.exp_add_of_commute hab ⟨_,ha⟩ ⟨_,hb⟩
  rw [actualPortAuxFiniteExpMixed432 _ _ hz,actualPortAuxFiniteExpMixed432 _ _ ha,actualPortAuxFiniteExpMixed432 _ _ hb,hsum] at h
  unfold actualPortGrassGaussian432
  simp only [map_sum,map_smul,map_pow,a,b] at *
  exact h

end
end Paper
#print axioms Paper.actualPortAuxBlockFormMixed432
#print axioms Paper.actualPortAuxFiniteExpMixed432
#print axioms Paper.actualPortAuxBlockGaussianProductMixed432
