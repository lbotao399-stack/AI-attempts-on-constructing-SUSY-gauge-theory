import XuGap.ExteriorResponse

/-!
# Simple bivectors supported on replicas
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*}

def repL (u : I → ℂ) : I ⊕ I → ℂ := Sum.elim u 0
def repR (u : I → ℂ) : I ⊕ I → ℂ := Sum.elim 0 u

theorem repR_neg (u : I → ℂ) : repR (-u) = -repR u := by
  funext a
  cases a <;> simp [repR]

theorem exterior_skew (u v : I → ℂ) : (exteriorPair u v)ᵀ = -exteriorPair u v := by
  ext
  simp only [transpose_apply,neg_apply,exteriorPair,sub_apply,vecMulVec_apply]
  ring

theorem exterior_repL (A E : CBlock I) (u v : I → ℂ) :
    jointForm A E + exteriorPair (repL u) (repL v) =
      jointForm (A + exteriorPair u v) E := by
  ext i j
  cases i <;> cases j <;> simp [repL,exteriorPair,jointForm,vecMulVec_apply]

theorem exterior_repR (A E : CBlock I) (u v : I → ℂ) :
    jointForm A E + exteriorPair (repR u) (repR v) =
      jointForm A (E + exteriorPair u v) := by
  ext i j
  cases i <;> cases j <;> simp [repR,exteriorPair,jointForm,vecMulVec_apply]

theorem exterior_diagonal (u v : I → ℂ) :
    exteriorPair (repL u) (repL v) - exteriorPair (repR u) (repR v) =
    jointForm (exteriorPair u v) (-exteriorPair u v) := by
  ext i j
  cases i <;> cases j <;> simp [repL,repR,exteriorPair,jointForm,vecMulVec_apply]

theorem exterior_cross (u v : I → ℂ) :
    exteriorPair (repL u) (repR v) - exteriorPair (repL v) (repR u) =
    fromBlocks 0 (exteriorPair u v) (exteriorPair u v) 0 := by
  ext i j
  cases i <;> cases j <;> simp [repL,repR,exteriorPair,vecMulVec_apply]
  ring

theorem exterior_pull [Fintype I] (Y : CBlock I) (u v : I → ℂ) :
    Yᵀ * exteriorPair u v * Y = exteriorPair (u ᵥ* Y) (v ᵥ* Y) := by
  have h (w z : I → ℂ) : vecMulVec w z = (vecMulVec z w)ᵀ := by
    ext
    exact mul_comm _ _
  rw [exteriorPair,mul_sub,shear_product,shear_product,mulVec_transpose,mulVec_transpose,
    sub_mul,h (_ ᵥ* Y) v,h (_ ᵥ* Y) u,shear_transpose,shear_transpose,exteriorPair]

end XuGap

#print axioms XuGap.repR_neg
#print axioms XuGap.exterior_skew
#print axioms XuGap.exterior_repL
#print axioms XuGap.exterior_repR
#print axioms XuGap.exterior_diagonal
#print axioms XuGap.exterior_cross
#print axioms XuGap.exterior_pull
