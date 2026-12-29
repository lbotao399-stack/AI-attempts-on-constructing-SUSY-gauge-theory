import XuGap.OriginalRNSelectedGrade851
import XuGap.OriginalRNReadMultiplierNorm851
namespace XuGap
noncomputable section
open Set
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {S:UnitResolution H} (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
  (hStar:∀ x:closure (range B),star (x:H→L[ℂ]H)∈closure (range B))
  (hS:∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),hStar x⟩=star (R x))
  (G:Grading S.smooth) (t:K→L[ℂ]K)
  (hRead:OriginalRNReadEq851 B R G.sign t)
include hStar hS hRead in
theorem originalRNSelectedGradeHermitian851:ContinuousLinearMap.adjoint t=t:=by
  have h:=originalRNReadEq_star851 B R hStar hS hRead
  rw [ContinuousLinearMap.star_eq_adjoint,G.hermitian,ContinuousLinearMap.star_eq_adjoint] at h
  obtain ⟨h0,h1⟩:=h
  obtain ⟨h0',h1'⟩:=hRead
  exact h1.symm.trans h1'
#print axioms originalRNSelectedGradeHermitian851
end
end XuGap
