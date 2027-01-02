import ActualPortAuxContactSpectator432
import ActualPortBerezinPerfectLight432
/-! The canonical linear whole contact agrees as an exterior polynomial
with actual ordered split contraction on every word, independently of
the physical Gaussian. Repeated coordinates are not discarded by fiat. -/
namespace Paper
open YM YM.CF Matrix Finset Module
noncomputable section
set_option maxHeartbeats 900000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortContactWholeWord432(B:Op n)
    (hB:actualPortBerezinLight432 (actualPortGrassGaussian432 B)≠0)(l:List n):
    actualPortAuxWholeContactPoly432 B (actualPortGrassWord432 l)=
      actualPortCenteredContactMap432 B 1 1 l:=by
  apply sub_eq_zero.mp
  apply actualPortBerezinPerfect432
  intro Q
  have h₁:=actualPortContactSpectatorPoly432 B hB Q (actualPortGrassWord432 l)
  have h₂:=actualPortContactSpectatorWord432 B hB Q l
  have hsplit:actualPortContactSplitAlg432 (actualPortGrassWord432 l)=
      (l.map fun i=>(1:ℂ) • actualPortGrassGen432 (Sum.inl i:n⊕n)+(1:ℂ) • actualPortGrassGen432 (Sum.inr i:n⊕n)).prod:=
    actualPortAuxSwapSigmaWord432 _
  rw [hsplit,h₂] at h₁
  have hρ:=mul_ne_zero (actualPortAuxBzBlockTopNonzero432 (n:=n)) hB
  have he:=mul_left_cancel₀ hρ h₁
  rw [mul_sub,map_sub,←he,sub_self]
end
end Paper
#print axioms Paper.actualPortContactWholeWord432
