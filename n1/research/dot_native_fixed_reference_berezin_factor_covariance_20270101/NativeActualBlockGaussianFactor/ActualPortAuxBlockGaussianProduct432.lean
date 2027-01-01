import ActualPortAuxNativeRightGaussian432
import Mathlib.RingTheory.Nilpotent.Exp

/-! Exact finite exterior factorization of a genuine block-diagonal
Gaussian; native nilpotence and actual commuting quadratic forms
justify the finite exponential, not an infinite formal series. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

def actualPortAuxFirstLin432:(n→ℂ)→ₗ[ℂ]((n⊕n)→ℂ) where
  toFun v:=Sum.elim v 0
  map_add' v w:=by funext i;cases i <;> simp
  map_smul' c v:=by funext i;cases i <;> simp

def actualPortAuxSecondLin432:(n→ℂ)→ₗ[ℂ]((n⊕n)→ℂ) where
  toFun v:=Sum.elim 0 v
  map_add' v w:=by funext i;cases i <;> simp
  map_smul' c v:=by funext i;cases i <;> simp

def actualPortAuxFirstAlg432:actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 (n⊕n):=
  ExteriorAlgebra.map actualPortAuxFirstLin432
def actualPortAuxSecondAlg432:actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 (n⊕n):=
  ExteriorAlgebra.map actualPortAuxSecondLin432

theorem actualPortAuxFirstGen432(i:n):
    actualPortAuxFirstAlg432 (actualPortGrassGen432 i)=actualPortGrassGen432 (Sum.inl i:n⊕n):=by
  unfold actualPortAuxFirstAlg432 actualPortGrassGen432
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1
  funext j
  cases j <;> simp [actualPortAuxFirstLin432,Pi.single_apply]

theorem actualPortAuxSecondGen432(i:n):
    actualPortAuxSecondAlg432 (actualPortGrassGen432 i)=actualPortGrassGen432 (Sum.inr i:n⊕n):=by
  unfold actualPortAuxSecondAlg432 actualPortGrassGen432
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1
  funext j
  cases j <;> simp [actualPortAuxSecondLin432,Pi.single_apply]

theorem actualPortAuxBlockForm432(A B:Op n):
    actualPortGrassForm432 (fromBlocks A 0 0 B)=
      actualPortAuxFirstAlg432 (actualPortGrassForm432 A)+
      actualPortAuxSecondAlg432 (actualPortGrassForm432 B):=by
  unfold actualPortGrassForm432
  simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
    Matrix.zero_apply,zero_smul,Finset.sum_const_zero,add_zero,zero_add,
    map_smul,map_sum,map_mul,actualPortAuxFirstGen432,actualPortAuxSecondGen432]
  rw [smul_add]

theorem actualPortAuxFormZero432 {m:Type*}[Fintype m][LinearOrder m]:
    actualPortGrassForm432 (0:Op m)=0:=by simp [actualPortGrassForm432]

theorem actualPortAuxFirstForm432(A:Op n):
    actualPortAuxFirstAlg432 (actualPortGrassForm432 A)=actualPortGrassForm432 (fromBlocks A 0 0 (0:Op n)):=by
  rw [actualPortAuxBlockForm432,actualPortAuxFormZero432,map_zero,add_zero]

theorem actualPortAuxSecondForm432(B:Op n):
    actualPortAuxSecondAlg432 (actualPortGrassForm432 B)=actualPortGrassForm432 (fromBlocks (0:Op n) 0 0 B):=by
  rw [actualPortAuxBlockForm432,actualPortAuxFormZero432,map_zero,zero_add]

local instance actualPortAuxRatAlg432 (m:Type*):Algebra ℚ (actualPortGrass432 m):=
  Algebra.compHom _ (algebraMap ℚ ℂ)

theorem actualPortAuxFiniteExp432 {m:Type*}[Fintype m][LinearOrder m]
    (x:actualPortGrass432 m)(k:ℕ)(h:x^k=0):
    IsNilpotent.exp x = ∑ i∈Finset.range k,(i.factorial:ℂ)⁻¹•x^i:=by
  rw [IsNilpotent.exp_eq_sum h]
  apply Finset.sum_congr rfl
  intro i hi
  change ((algebraMap ℚ ℂ ((i.factorial:ℚ)⁻¹)) • x^i)=_
  rw [map_inv₀,map_natCast]

theorem actualPortAuxBlockGaussianProduct432(A B:Op n):
    actualPortGrassGaussian432 (fromBlocks A 0 0 B)=
      actualPortAuxFirstAlg432 (actualPortGrassGaussian432 A)*
      actualPortAuxSecondAlg432 (actualPortGrassGaussian432 B):=by
  let a:=actualPortAuxFirstAlg432 (actualPortGrassForm432 A)
  let b:=actualPortAuxSecondAlg432 (actualPortGrassForm432 B)
  have ha:a^(Fintype.card n+1)=0:=by
    unfold a
    rw [←map_pow,actualPortAuxFormPowerZero432,map_zero]
  have hb:b^(Fintype.card n+1)=0:=by
    unfold b
    rw [←map_pow,actualPortAuxFormPowerZero432,map_zero]
  have hab:Commute a b:=by
    unfold a
    rw [actualPortAuxFirstForm432]
    exact actualPortGrassFormCommute432 _ _
  have hsum:a+b=actualPortGrassForm432 (fromBlocks A 0 0 B):=
    (actualPortAuxBlockForm432 A B).symm
  have hz:(a+b)^(Fintype.card (n⊕n)+1)=0:=by rw [hsum,actualPortAuxFormPowerZero432]
  have h:=IsNilpotent.exp_add_of_commute hab ⟨_,ha⟩ ⟨_,hb⟩
  rw [actualPortAuxFiniteExp432 _ _ hz,actualPortAuxFiniteExp432 _ _ ha,actualPortAuxFiniteExp432 _ _ hb,hsum] at h
  unfold actualPortGrassGaussian432
  simp only [map_sum,map_smul,map_pow,a,b] at *
  exact h

end
end Paper
#print axioms Paper.actualPortAuxBlockForm432
#print axioms Paper.actualPortAuxFiniteExp432
#print axioms Paper.actualPortAuxBlockGaussianProduct432
