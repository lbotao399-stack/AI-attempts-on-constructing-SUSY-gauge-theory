import XuGap.ActualFaithfulLabelPoint
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H ι L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (Z:ContinuumSector S L ι)
  (K:ActualOperators8Labels Z.fields) (A:ActualFreeFZAnchors Z.fields)
  (L₀:ActualFreeLabelClosure Z.fields)
/-- The same physical vacuum mean of the literal original field,
on any sharp cut containing that vacuum. -/
theorem actualFaithfulLabel_vacuum (i:ι) (E:ℝ)
    (hv:S.cut E (Z.fields.vacuum:H)=(Z.fields.vacuum:H)):
    ⟪(Z.fields.vacuum:H),(actualFaithfulChart Z K A L₀).full
      (actualFaithfulLabel Z K A i) E (Z.fields.vacuum:H)⟫_ℂ=
      (Z.fields.form i).read 0 Z.fields.vacuum Z.fields.vacuum:=by
  have he:(S.input E).includeBand (Z.fields.vacuum:H)=Z.fields.vacuum:=Subtype.ext hv
  rw [actualFaithfulLabel_full,physicalPoint_element]
  simp only [he]
#print axioms XuGap.actualFaithfulLabel_vacuum
end XuGap
