import XuGap.ActualPairUniformRegular
noncomputable section
namespace XuGap
variable {H ι L α β:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
omit [CompleteSpace H] in
theorem ActualUniformSeminormRegular.comp {D:α→Module.End ℂ S.resolution.smooth}
    (hD:ActualUniformSeminormRegular S D) (f:β→α):
    ActualUniformSeminormRegular S (D∘f):=by
  intro p
  obtain ⟨m,C,hC,h⟩:=hD p
  exact ⟨m,C,hC,fun a=>h (f a)⟩
theorem actualPairCentered_familyUniform (A B:α→Module.End ℂ S.resolution.smooth)
    (hA:ActualUniformSeminormRegular S A) (hB:ActualUniformSeminormRegular S B) (d:α→Spatial):
    ActualUniformSeminormRegular S (fun a=>actualCenteredCore X (actualPairReal (S:=S) (A a) (B a) (d a)))∧
      ActualUniformSeminormRegular S (fun a=>actualCenteredCore X (actualPairImag (S:=S) (A a) (B a) (d a))):=by
  have ha:=ActualUniformSeminormRegular.shift S hA (fun a=>spaceVector (d a))
  have hb:=ActualUniformSeminormRegular.shift S hB (fun a=>spaceVector (d a))
  have hC:ActualUniformSeminormRegular S (fun a=>actualSpatialPair (S:=S) (A a) (B a) 0 (d a)):=by
    unfold actualSpatialPair actualSpatialOdd
    simp only [map_zero,actualPairShiftCore_zero]
    exact ActualUniformSeminormRegular.add S (ActualUniformSeminormRegular.mul S hB ha) (ActualUniformSeminormRegular.mul S ha hB)
  have hC':ActualUniformSeminormRegular S (fun a=>actualSpatialPairStar (S:=S) (A a) (B a) 0 (d a)):=by
    unfold actualSpatialPairStar actualSpatialPair actualSpatialOdd
    simp only [map_zero,actualPairShiftCore_zero]
    exact ActualUniformSeminormRegular.add S (ActualUniformSeminormRegular.mul S hb hA) (ActualUniformSeminormRegular.mul S hA hb)
  exact ⟨actualUniformSeminorm_center X (ActualUniformSeminormRegular.smul S (ActualUniformSeminormRegular.add S hC hC') _),
    actualUniformSeminorm_center X (ActualUniformSeminormRegular.smul S (ActualUniformSeminormRegular.sub S hC hC') _)⟩
#print axioms XuGap.ActualUniformSeminormRegular.comp
#print axioms XuGap.actualPairCentered_familyUniform
end XuGap
