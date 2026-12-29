import XuGap.OriginalShortProjectedPair851
import Mathlib.Analysis.InnerProductSpace.Basic
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {F:Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
 (P M G:F→ₗ[ℂ]F)
 (hP:∀ x y,⟪P x,y⟫_ℂ=⟪x,P y⟫_ℂ)
 (hIdem:∀ x,P (P x)=P x)
 (hM:∀ x,P (M (x-P x))=M x-P x)
 (hG:∀ x,P (G (x-P x))=G x-P x)
include hP hM in
/-- Phase(1) literal projected creation/removal scalar in original
source order, from actual projected letters and the same compressed M.
P is the original orthogonal occupied projection. -/
theorem originalShortProjectedScalar851 (x y:F):
    ⟪P y,M (x-P x)⟫_ℂ=⟪y,M x-P x⟫_ℂ:=by rw [hP,hM]
include hP hG in
theorem originalShortGraphScalar851 (x y:F):
    ⟪P y,G (x-P x)⟫_ℂ=⟪y,G x-P x⟫_ℂ:=by rw [hP,hG]
include hP hIdem in
/-- The projected mixed anticommutator vanishes exactly. Reverse order
therefore negates the projected pair, not the raw complementary pair. -/
theorem originalShortProjectedAnti851 (x y:F):⟪P y,x-P x⟫_ℂ=0:=by
  rw [hP,map_sub,hIdem,sub_self,inner_zero_right]
include hP hIdem hM in
theorem originalShortProjectedReverse851 (x y:F):
    ⟪P y,(x-P x)-M (x-P x)⟫_ℂ= -⟪y,M x-P x⟫_ℂ:=by
  rw [inner_sub_right,originalShortProjectedAnti851 P hP hIdem,
    originalShortProjectedScalar851 P M hP hM,zero_sub]
#print axioms originalShortProjectedScalar851
#print axioms originalShortGraphScalar851
#print axioms originalShortProjectedAnti851
#print axioms originalShortProjectedReverse851
end
end XuGap.NativeSchwartz
