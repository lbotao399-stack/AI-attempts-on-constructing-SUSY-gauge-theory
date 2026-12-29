import XuGap.ActualCommonRNSpectralClosureRead
import XuGap.ActualCommonRNSpectralRiesz
import XuGap.ActualCommonRNPhysicalPrimitive
noncomputable section
open Set MeasureTheory Filter Topology
open scoped CompactlySupported InnerProductSpace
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
/-- Exact localized read of the actual compact real test. The coefficient
is the same measurable original RN mixed density appearing in the
selected Riesz integral; all measurable central regions A are retained. -/
theorem actualRNLocalizedCompact (v:H) (f:C_c(FourMomentum,ℝ)) (A:Set Λ) (hA:MeasurableSet A):
    (∫ l in A,(actualCommonCentralRNGram p P v (S.read (actualCompactRealSymbol f) v) l).re
      ∂actualCommonCenterMeasure p P)=∫ q,f q ∂S.μ (p A v):=by
  have hComm:Commute (p A) (S.read (actualCompactRealSymbol f)):=by
    exact actualSectorsReadComm S (p A)
      (actualCommonGraph_U F hDense hGround (actualCommonGraph_atomCovariant hTrans) (p A) (P.graph A hA))
      (actualCompactRealSymbol_bounded f)
  have h:=actualCommonCentralRNGram_read p P hDense hGround hTrans v (S.read (actualCompactRealSymbol f) v) A hA
  have hi:Integrable (actualCommonCentralRNGram p P v (S.read (actualCompactRealSymbol f) v))
      ((actualCommonCenterMeasure p P).restrict A):=
    (actualCommonCentralRNGram_integrable p P _ _).integrableOn
  have e:=congrArg Complex.re h
  change RCLike.re (∫ l in A,actualCommonCentralRNGram p P v (S.read (actualCompactRealSymbol f) v) l
    ∂actualCommonCenterMeasure p P)=_ at e
  rw [←integral_re hi] at e
  have hh:p A (S.read (actualCompactRealSymbol f) v)=S.read (actualCompactRealSymbol f) (p A v):=
    congrArg (fun B:H→L[ℂ]H=>B v) hComm.eq
  rw [hh,S.measure (actualCompactRealSymbol_bounded f)] at e
  change _=(∫ q,(f q:ℂ) ∂S.μ (p A v)).re at e
  rw [integral_complex_ofReal,Complex.ofReal_re] at e
  exact e

#print axioms XuGap.actualRNLocalizedCompact
end XuGap
