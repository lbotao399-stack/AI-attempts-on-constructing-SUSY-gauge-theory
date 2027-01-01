import ActualHistoryC3HodgeProjection432
import Mathlib.Analysis.Real.Sqrt

/-! Physical Euclidean energy computed in actual finite three-face
coordinates; exact conjugate pairing, PSD, and orthogonal norms. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder
def actualHistVecNormSq432 {I:Type}[Fintype I](z:I→ℂ):ℝ:=∑i,‖z i‖^2
def actualHistVecPair432 {I:Type}[Fintype I](z w:I→ℂ):ℂ:=star z ⬝ᵥ w
def actualHistVecQuad432 {I:Type}[Fintype I](B:Matrix I I ℂ)(z:I→ℂ):ℝ:=
  (actualHistVecPair432 z (B*ᵥ z)).re

theorem actualHistVecNormSqNonneg432 {I:Type}[Fintype I](z:I→ℂ):
    0≤actualHistVecNormSq432 z:=Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem actualHistVecPairSelf432 {I:Type}[Fintype I](z:I→ℂ):
    actualHistVecPair432 z z=(actualHistVecNormSq432 z:ℂ):=by
  unfold actualHistVecPair432 actualHistVecNormSq432 dotProduct
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  have h:=Complex.normSq_eq_conj_mul_self (z:=z i)
  rw [Complex.normSq_eq_norm_sq] at h
  push_cast at h
  exact h.symm

theorem actualHistVecPairReverse432 {I:Type}[Fintype I](z w:I→ℂ):
    star (actualHistVecPair432 z w)=actualHistVecPair432 w z:=by
  unfold actualHistVecPair432 dotProduct
  simp only [star_sum,star_mul,Pi.star_apply,star_star,mul_comm]

theorem actualHistVecNormOrthogonal432 {I:Type}[Fintype I](z w:I→ℂ)
    (h:actualHistVecPair432 z w=0):
    actualHistVecNormSq432 (z+w)=actualHistVecNormSq432 z+actualHistVecNormSq432 w:=by
  have h':actualHistVecPair432 w z=0:=by rw [←actualHistVecPairReverse432,h,star_zero]
  have hh:actualHistVecPair432 (z+w) (z+w)=actualHistVecPair432 z z+
    actualHistVecPair432 w w:=by
    unfold actualHistVecPair432 at *
    rw [star_add,add_dotProduct,dotProduct_add,dotProduct_add,h,h',add_zero,zero_add]
  simp only [actualHistVecPairSelf432] at hh
  exact_mod_cast hh

theorem actualHistC3HodgeNorm432 (p:HistMomentum)(hp:histQ p≠0)(z:HistThree→ℂ):
    actualHistVecNormSq432 z=actualHistVecNormSq432 (actualHistC3RangePart432 p z)+
      actualHistVecNormSq432 (actualHistC3ComplementPart432 p z):=by
  calc
    _=actualHistVecNormSq432 (actualHistC3RangePart432 p z+actualHistC3ComplementPart432 p z):=by rw [actualHistC3ProjectionSum432 p hp z]
    _=_:=actualHistVecNormOrthogonal432 _ _ (actualHistC3Orthogonal432 p z)

theorem actualHistVecQuadSubScalar432 {I:Type}[Fintype I][DecidableEq I]
    (B:Matrix I I ℂ)(m:ℝ)(z:I→ℂ):
    actualHistVecQuad432 (B-(m:ℂ) • (1:Matrix I I ℂ)) z=
      actualHistVecQuad432 B z-m*actualHistVecNormSq432 z:=by
  unfold actualHistVecQuad432
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,actualHistVecPair432,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h:=congrArg Complex.re (actualHistVecPairSelf432 z)
  change (star z ⬝ᵥ z).re=_ at h
  rw [h]
  simp

theorem actualHistVecQuadPSD432 {I:Type}[Fintype I][DecidableEq I]
    (B:Matrix I I ℂ)(m:ℝ)(hB:B.IsHermitian)
    (h:∀z:I→ℂ,m*actualHistVecNormSq432 z≤actualHistVecQuad432 B z):
    (B-(m:ℂ) • (1:Matrix I I ℂ)).PosSemidef:=by
  have hH:(B-(m:ℂ) • (1:Matrix I I ℂ)).IsHermitian:=
    hB.sub (Matrix.isHermitian_one.smul (by unfold IsSelfAdjoint; simp))
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH
  intro z
  rw [Complex.nonneg_iff]
  constructor
  · have h0:=actualHistVecQuadSubScalar432 B m z
    change (star z ⬝ᵥ ((B-(m:ℂ) • (1:Matrix I I ℂ))*ᵥ z)).re=_ at h0
    rw [h0]
    exact sub_nonneg.mpr (h z)
  · symm
    exact hH.im_star_dotProduct_mulVec_self z

theorem actualHistVecQuadRangeFromPSD432 {I:Type}[Fintype I][DecidableEq I]
    (B:Matrix I I ℂ)(m:ℝ)(z:I→ℂ)
    (h:0≤star z ⬝ᵥ ((B-(m:ℂ) • (1:Matrix I I ℂ))*ᵥ z)):
    m*actualHistVecNormSq432 z≤actualHistVecQuad432 B z:=by
  have h0:=actualHistVecQuadSubScalar432 B m z
  change (star z ⬝ᵥ ((B-(m:ℂ) • (1:Matrix I I ℂ))*ᵥ z)).re=_ at h0
  have hr:0≤(star z ⬝ᵥ ((B-(m:ℂ) • (1:Matrix I I ℂ))*ᵥ z)).re:=(Complex.nonneg_iff.mp h).1
  rw [h0] at hr
  linarith

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistC3HodgeNorm432
#print axioms Step17Source.Occupied.HardTwo.actualHistVecQuadPSD432
#print axioms Step17Source.Occupied.HardTwo.actualHistVecQuadRangeFromPSD432
