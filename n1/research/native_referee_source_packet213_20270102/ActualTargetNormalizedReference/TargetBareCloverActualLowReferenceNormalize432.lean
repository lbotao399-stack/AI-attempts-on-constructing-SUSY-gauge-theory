import TargetBareCloverLowPairStrengthFunctionalThin432
import TargetBareCloverActualFirstPrincipalInversePrice432

/-! Actual target low reference linear map and exact same-reference
normalization on any actual finite bare column roster. The reader here
is the literal radial/exterior `actualLowReader`, not a newly supplied
abstract P. The reference columns are the original TargetFree.columns.
A generated interacting B and invertibility of its actual reading still
have to be proved on the selected physical trajectory. -/
namespace TargetBareClover
open TargetReconstruction Paper TargetFree TargetLabelMotion Matrix Complex
open scoped BigOperators Classical
noncomputable section

theorem actualFirstPrincipalLabelReentry432 : ActualFirstPrincipalLabel432=Labels:=rfl

def actualLowReadMap432 : Bare→ₗ[ℂ](Labels→ℂ):=LinearMap.pi actualLowReader

def actualLowDesignMap432 (B:Labels→Bare) : (Labels→ℂ)→ₗ[ℂ]Bare:=
  Fintype.linearCombination ℂ B

def actualLowReadMatrix432 (B:Labels→Bare):Matrix Labels Labels ℂ:=
  fun l r=>actualLowReader l (B r)

theorem actualLowDesignRead432(B:Labels→Bare)(v:Labels→ℂ):
    actualLowReadMap432 (actualLowDesignMap432 B v)=(actualLowReadMatrix432 B)*ᵥv:=by
  funext l
  simp only [actualLowDesignMap432,Fintype.linearCombination_apply,actualLowReadMap432,
    LinearMap.pi_apply,map_sum,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,
    actualLowReadMatrix432]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem actualLowReferenceReadMatrix432:
    actualLowReadMatrix432 (columns reference spinPair)=1:=by
  classical
  ext l r
  simp [actualLowReadMatrix432,actualLowColumnRead,Matrix.one_apply,eq_comm]

theorem actualLowReferenceRightInverse432:
    (actualLowReadMap432.comp (actualLowDesignMap432 (columns reference spinPair)))=
      LinearMap.id:=by
  apply LinearMap.ext
  intro v
  funext l
  change actualLowReadMap432 (actualLowDesignMap432 (columns reference spinPair) v) l = v l
  rw [actualLowDesignRead432,actualLowReferenceReadMatrix432,
    Matrix.one_mulVec]

def actualNormalizedLowColumn432(B:Labels→Bare)(r:Labels):Bare:=
  actualLowDesignMap432 B ((actualLowReadMatrix432 B)⁻¹*ᵥPi.single r 1)

theorem actualNormalizedLowColumnRead432(B:Labels→Bare)
    (h:IsUnit (actualLowReadMatrix432 B).det)(r:Labels):
    actualLowReadMap432 (actualNormalizedLowColumn432 B r)=Pi.single r 1:=by
  classical
  unfold actualNormalizedLowColumn432
  rw [actualLowDesignRead432,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ h,Matrix.one_mulVec]

theorem actualNormalizedLowColumnZeroRead432(B C:Labels→Bare)
    (hB:IsUnit (actualLowReadMatrix432 B).det)(hC:IsUnit (actualLowReadMatrix432 C).det)(r:Labels):
    actualLowReadMap432 (actualNormalizedLowColumn432 B r-actualNormalizedLowColumn432 C r)=0:=by
  rw [map_sub,actualNormalizedLowColumnRead432 B hB,actualNormalizedLowColumnRead432 C hC,sub_self]

end
end TargetBareClover
#print axioms TargetBareClover.actualLowReferenceRightInverse432
#print axioms TargetBareClover.actualNormalizedLowColumnRead432
#print axioms TargetBareClover.actualNormalizedLowColumnZeroRead432
