import ActualOldNativeAnnularThinFirstVariationTaylor432
import ActualOldNativeSignedFullDirectionalDQ432
import ActualOldNativeSignedFrameInputNormCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
noncomputable section

/-- Exact same signed original physical row as existing native C2
primary proof. Thin first-variation route only, with the same
actual negative stored predecessor and 3-color transposition. -/
theorem actualOldNativeAnnularThinSignedFineTaylor432
    (N:ℕ+)[NeZero N.val](U:Config N.val)(w:ActualFrameInput N.val)
    (h:ActualOldNativeAffineChannel432)(x:Site N.val)(μ ν:Fin 4)(c:Fin 3):
    let V:=actualOldNativeAffineSignedField432 U h
    let DF:=fun q:ActualOldDirectCol432 N=>actualOldNativeAffinePhysicalColumn432 U h
      (fun p=>actualNativeCurvatureJet V x μ ν p.1 p.2 c) q
    |faceK (actualOldNativeAffineSignedField432 (actualOldPhysicalInsertedField432 U w) h) x μ ν c-
      faceK V x μ ν c-(∑q:ActualOldDirectCol432 N,w q*DF q)|≤96*(2*‖w‖)^2:=by
  intro V DF
  let wH:=actualOldNativeSignedFrameInput432 U h w
  have hprice:=actualOldNativeAnnularThinPhysicalFineTaylor432 V wH x μ ν c
  have he:(∑p:ActualOldDirectCol432 N,wH p*actualNativeCurvatureJet V x μ ν p.1 p.2 c)=
      ∑q:ActualOldDirectCol432 N,w q*DF q:=
    actualOldNativeSignedDirectionalColumnSum432 U h w (fun p=>actualNativeCurvatureJet V x μ ν p.1 p.2 c)
  rw [he] at hprice
  rw [actualOldNativeSignedInputInsertion432]
  refine hprice.trans ?_
  exact mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2
      (actualOldNativeSignedFrameInputNorm432 U h w)) (by norm_num)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularThinSignedFineTaylor432
