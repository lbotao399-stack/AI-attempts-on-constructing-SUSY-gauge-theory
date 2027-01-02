import ActualOldNativeAnnularPhysicalFineTaylor432
import ActualOldNativeSignedFullDirectionalDQ432
import ActualOldNativeSignedCopiedInputNorm432
import ActualOldNativeAllChannelCopiedAffineRows432
/-! Exact physical signed-channel fine primary Taylor price with
the original signed affine column. The unchanged actual read
direction includes the true negative stored predecessor and
base adjoint; no frozen Ad along distinct marks. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section

theorem actualOldNativeAnnularSignedFineTaylor432:
    ∃D:ℝ,1≤D∧∀(N:ℕ+)[NeZero N.val],∀(U:Config N.val)(w:ActualFrameInput N.val)
      (h:ActualOldNativeAffineChannel432)(x:Site N.val)(μ ν:Fin 4)(c:Fin 3),
      let V:=actualOldNativeAffineSignedField432 U h
      let DF:=fun q:ActualOldDirectCol432 N=>actualOldNativeAffinePhysicalColumn432 U h
        (fun p=>actualNativeCurvatureJet V x μ ν p.1 p.2 c) q
      |faceK (actualOldNativeAffineSignedField432 (actualOldPhysicalInsertedField432 U w) h) x μ ν c
        -faceK V x μ ν c-(∑q:ActualOldDirectCol432 N,w q*DF q)|≤
        ‖rawTopColorCoeffCLM432 c‖*(4*D)^2*(2*‖w‖)^2:=by
  obtain ⟨D,hD,hJ⟩:=actualOldNativeAnnularPhysicalFineTaylor432
  refine ⟨D,hD,?_⟩
  intro N _ U w h x μ ν c V DF
  let wH:=actualOldNativeSignedFrameInput432 U h w
  have hprice:=hJ N V wH x μ ν c
  have he:(∑p:ActualOldDirectCol432 N,wH p*actualNativeCurvatureJet V x μ ν p.1 p.2 c)=
      ∑q:ActualOldDirectCol432 N,w q*DF q:=
    actualOldNativeSignedDirectionalColumnSum432 U h w (fun p=>actualNativeCurvatureJet V x μ ν p.1 p.2 c)
  rw [he] at hprice
  rw [actualOldNativeSignedInputInsertion432]
  refine hprice.trans ?_
  exact mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2
      (actualOldNativeSignedFrameInputNorm432 U h w)) (by positivity)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSignedFineTaylor432
