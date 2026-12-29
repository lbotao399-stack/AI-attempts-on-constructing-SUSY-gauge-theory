import XuGap.ActualSectorsWordComm

/-! Compact tests detect the weak graph relation on two specified smooth vectors. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : JointSpectrum H} (F : ContinuumFields S.resolution ι)

theorem actualDiagonalPoint_graphTest (X : H →L[ℂ] H)
    (hX : GraphComm S.resolution.dense (F.fields univ) X)
    (u0 v0 u1 v1 : S.resolution.smooth)
    (hu : (u1:H) = ContinuousLinearMap.adjoint X (u0:H))
    (hv : (v1:H) = X (v0:H)) (i : ι) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) :
    (∫ y, f y * (F.form i).read y u1 v0) = ∫ y, f y * (F.form i).read y u0 v1 := by
  let B : F.fields univ := ⟨F.smear i f, i, f, hf, subset_univ _, rfl⟩
  rw [← F.sample i f hf,← F.sample i f hf,hu,ContinuousLinearMap.adjoint_inner_left]
  have h := actualSectorsAtom_weakComm F X hX B u0 v0
  rw [← hv] at h
  refine h.trans ?_
  exact (inner_conj_symm _ _).symm.trans
    ((congrArg conj (B.val.formal v1 u0).symm).trans (inner_conj_symm _ _))

#print axioms XuGap.actualDiagonalPoint_graphTest
end XuGap
