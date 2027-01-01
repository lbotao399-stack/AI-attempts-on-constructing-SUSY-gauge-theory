import ActualHistoryC3HodgeIdentity432

/-! Exact orthogonal decomposition of every actual three-form away
from a harmonic mode. All projected components use the original
literal D2/D3: qnorm² is the actual four-axis symbol. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualHistC3RangePart432 (p:HistMomentum)(z:HistThree→ℂ):HistThree→ℂ:=
  ((actualHistQNormSq432 p:ℂ)⁻¹) •
    (histDnext 2 p *ᵥ ((histDnext 2 p)ᴴ *ᵥ z))

def actualHistC3ComplementPart432 (p:HistMomentum)(z:HistThree→ℂ):HistThree→ℂ:=
  ((actualHistQNormSq432 p:ℂ)⁻¹) •
    ((histDnext 3 p)ᴴ *ᵥ (histDnext 3 p *ᵥ z))

theorem actualHistC3ProjectionSum432 (p:HistMomentum)(hp:histQ p≠0)(z:HistThree→ℂ):
    actualHistC3RangePart432 p z+actualHistC3ComplementPart432 p z=z:=by
  have hs:(actualHistQNormSq432 p:ℂ)≠0:=by
    exact_mod_cast (actualHistQNormSqPositive432 p hp).ne'
  have h:=congrArg (fun A:Matrix HistThree HistThree ℂ=>A*ᵥz)
    (actualHistThreeFormHodgeIdentity432 p)
  simp only [Matrix.add_mulVec,←Matrix.mulVec_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at h
  unfold actualHistC3RangePart432 actualHistC3ComplementPart432
  rw [←smul_add,h,smul_smul,inv_mul_cancel₀ hs,one_smul]

theorem actualHistC3RangePartKernel432 (p:HistMomentum)(z:HistThree→ℂ):
    histDnext 3 p *ᵥ actualHistC3RangePart432 p z=0:=by
  unfold actualHistC3RangePart432
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,actualHistD3D2Zero432,Matrix.zero_mulVec,smul_zero]

theorem actualHistC3ComplementPartAdjointKernel432 (p:HistMomentum)(z:HistThree→ℂ):
    (histDnext 2 p)ᴴ *ᵥ actualHistC3ComplementPart432 p z=0:=by
  have h:(histDnext 2 p)ᴴ*(histDnext 3 p)ᴴ=0:=by
    rw [←Matrix.conjTranspose_mul,actualHistD3D2Zero432,Matrix.conjTranspose_zero]
  unfold actualHistC3ComplementPart432
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,h,Matrix.zero_mulVec,smul_zero]

theorem actualHistC3ComplementPartEigen432 (p:HistMomentum)(z:HistThree→ℂ):
    ((histDnext 3 p)ᴴ*histDnext 3 p)*ᵥ actualHistC3ComplementPart432 p z=
      (actualHistQNormSq432 p:ℂ) • actualHistC3ComplementPart432 p z:=by
  have h:=congrArg (fun A:Matrix HistThree HistThree ℂ=>A*ᵥactualHistC3ComplementPart432 p z)
    (actualHistThreeFormHodgeIdentity432 p)
  simp only [Matrix.add_mulVec,←Matrix.mulVec_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at h
  rw [actualHistC3ComplementPartAdjointKernel432,Matrix.mulVec_zero,zero_add] at h
  rwa [Matrix.mulVec_mulVec] at h

theorem actualHistC3Orthogonal432 (p:HistMomentum)(z:HistThree→ℂ):
    star (actualHistC3RangePart432 p z) ⬝ᵥ actualHistC3ComplementPart432 p z=0:=by
  unfold actualHistC3RangePart432
  rw [star_smul,smul_dotProduct,Matrix.star_mulVec,←Matrix.dotProduct_mulVec,
    actualHistC3ComplementPartAdjointKernel432]
  simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistC3ProjectionSum432
#print axioms Step17Source.Occupied.HardTwo.actualHistC3ComplementPartEigen432
#print axioms Step17Source.Occupied.HardTwo.actualHistC3Orthogonal432
