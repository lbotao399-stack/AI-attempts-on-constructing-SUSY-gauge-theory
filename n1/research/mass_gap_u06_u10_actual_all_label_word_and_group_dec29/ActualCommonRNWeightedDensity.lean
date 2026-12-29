import XuGap.ActualCommonRNSpectralSummable
import XuGap.ActualCommonRNGramHermitian
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
include hDense hGround hTrans in
theorem actualRNRealScaleDensity_ae (v:H) (c:ℝ):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      actualCommonCentralRN p P ((c:ℂ)•v) l=c^2*actualCommonCentralRN p P v l:=by
  let w:ℕ→H:=fun _=>v
  let a:Fin 1→ℂ:=fun _=>c
  filter_upwards [actualCommonRNGramQuad_ae p P hDense hGround hTrans w a,
    actualCommonRNGram_diagonal p P hDense hGround hTrans v] with l hl hd
  change actualCommonRNGramQuad p P w a l=(actualCommonCentralRN p P (∑ i,a i•w i) l:ℂ) at hl
  simp [actualCommonRNGramQuad,Fin.sum_univ_one,w,a] at hl
  rw [hd] at hl
  rw [pow_two]
  exact_mod_cast hl.symm
#print axioms XuGap.actualRNRealScaleDensity_ae
end XuGap
