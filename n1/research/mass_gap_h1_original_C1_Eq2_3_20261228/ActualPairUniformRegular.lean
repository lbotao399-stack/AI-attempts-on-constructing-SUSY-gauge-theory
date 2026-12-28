import XuGap.ActualUniformSeminorm
import XuGap.ActualPairCenterSplit
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H ι L α:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
theorem actualUniformSeminorm_center {D:α→Module.End ℂ S.resolution.smooth}
    (hD:ActualUniformSeminormRegular S D):
    ActualUniformSeminormRegular S (fun d=>actualCenteredCore X (D d)):=by
  obtain ⟨n,C,hC,hNorm⟩:=ActualUniformSeminormRegular.norm S hD
  let Ω:=X.fields.vacuum
  let K:=C*S.resolution.pieces.p n Ω
  have hK:0≤K:=by unfold K;positivity
  have hω (d:α):‖⟪(Ω:H),(D d Ω:H)⟫_ℂ‖≤K:=by
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hNorm d Ω) (norm_nonneg _)).trans_eq
      (by rw [show ‖(Ω:H)‖=1 from X.fields.normalized,one_mul]))
  intro m
  obtain ⟨k,B,hB,hBound⟩:=hD m
  refine ⟨max k m,B+K,by positivity,fun d v=>?_⟩
  unfold actualCenteredCore
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply]
  rw [add_mul]
  refine (map_sub_le_add _ _ _).trans (add_le_add ((hBound d v).trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (S.resolution.pieces.mono (le_max_left _ _) v) hB
  · rw [map_smul_eq_mul]
    exact mul_le_mul (hω d) (S.resolution.pieces.mono (le_max_right _ _) v) (apply_nonneg _ _) hK

omit [CompleteSpace H] in
theorem actualPairRealImag_uniform (A B:Module.End ℂ S.resolution.smooth)
    (hA:ActualSeminormRegular S A) (hB:ActualSeminormRegular S B):
    ActualUniformSeminormRegular S (fun d:Spatial=>actualPairReal (S:=S) A B d)∧
      ActualUniformSeminormRegular S (fun d:Spatial=>actualPairImag (S:=S) A B d):=by
  have ha0:ActualUniformSeminormRegular S (fun _:Spatial=>A):=ActualUniformSeminormRegular.constant S A hA
  have hb0:ActualUniformSeminormRegular S (fun _:Spatial=>B):=ActualUniformSeminormRegular.constant S B hB
  have ha:=ActualUniformSeminormRegular.shift S ha0 (fun d:Spatial=>spaceVector d)
  have hb:=ActualUniformSeminormRegular.shift S hb0 (fun d:Spatial=>spaceVector d)
  have hC:ActualUniformSeminormRegular S (fun d:Spatial=>actualSpatialPair (S:=S) A B 0 d):=by
    unfold actualSpatialPair actualSpatialOdd
    simp only [map_zero,actualPairShiftCore_zero]
    exact ActualUniformSeminormRegular.add S (ActualUniformSeminormRegular.mul S hb0 ha) (ActualUniformSeminormRegular.mul S ha hb0)
  have hC':ActualUniformSeminormRegular S (fun d:Spatial=>actualSpatialPairStar (S:=S) A B 0 d):=by
    unfold actualSpatialPairStar actualSpatialPair actualSpatialOdd
    simp only [map_zero,actualPairShiftCore_zero]
    exact ActualUniformSeminormRegular.add S (ActualUniformSeminormRegular.mul S hb ha0) (ActualUniformSeminormRegular.mul S ha0 hb)
  exact ⟨ActualUniformSeminormRegular.smul S (ActualUniformSeminormRegular.add S hC hC') _,
    ActualUniformSeminormRegular.smul S (ActualUniformSeminormRegular.sub S hC hC') _⟩
theorem actualPairCentered_uniform (A B:Module.End ℂ S.resolution.smooth)
    (hA:ActualSeminormRegular S A) (hB:ActualSeminormRegular S B):
    ActualUniformSeminormRegular S (fun d:Spatial=>actualCenteredCore X (actualPairReal (S:=S) A B d))∧
      ActualUniformSeminormRegular S (fun d:Spatial=>actualCenteredCore X (actualPairImag (S:=S) A B d)):=by
  obtain ⟨hR,hI⟩:=actualPairRealImag_uniform A B hA hB
  exact ⟨actualUniformSeminorm_center X hR,actualUniformSeminorm_center X hI⟩
#print axioms XuGap.actualUniformSeminorm_center
#print axioms XuGap.actualPairRealImag_uniform
#print axioms XuGap.actualPairCentered_uniform
end XuGap
