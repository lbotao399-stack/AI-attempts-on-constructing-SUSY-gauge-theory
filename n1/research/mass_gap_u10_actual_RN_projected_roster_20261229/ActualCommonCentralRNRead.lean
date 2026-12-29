import XuGap.ActualCommonCentralVectorMeasure
noncomputable section
open Set MeasureTheory Filter
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)

/-- The actual diagonal Gram density of an original Hilbert vector is
the Radon-Nikodym derivative of its same-center vector measure. -/
def actualCommonCentralRN (u:H) (l:Λ):ℝ:=
  ((actualCommonCentralVectorMeasure p P u).rnDeriv (actualCommonCenterMeasure p P) l).toReal

theorem actualCommonCentralRN_integrable (u:H):
    Integrable (actualCommonCentralRN p P u) (actualCommonCenterMeasure p P):=by
  letI:=actualCommonCentralVectorMeasure_finite p P u
  have h:=Measure.integrableOn_toReal_rnDeriv (μ:=actualCommonCentralVectorMeasure p P u)
    (ν:=actualCommonCenterMeasure p P) (s:=univ) (measure_ne_top _ _)
  simpa only [actualCommonCentralRN,integrableOn_univ] using h

variable (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include hDense hGround hTrans in
theorem actualCommonCentralRN_read (u:H) (A:Set Λ) (hA:MeasurableSet A):
    ∫ l in A,actualCommonCentralRN p P u l ∂actualCommonCenterMeasure p P=‖p A u‖^2:=by
  letI:=actualCommonCentralVectorMeasure_finite p P u
  letI:=actualCommonCenterMeasure_probability p P
  unfold actualCommonCentralRN
  rw [Measure.setIntegral_toReal_rnDeriv (actualCommonCentralVectorMeasure_ac p P hDense hGround hTrans u),
    measureReal_def,actualCommonCentralVectorMeasure_apply _ _ _ _ hA,
    ENNReal.toReal_ofReal (sq_nonneg _)]

include hDense hGround hTrans in
theorem actualCommonCentralRN_normalized:
    actualCommonCentralRN p P (F.vacuum:H)=ᵐ[actualCommonCenterMeasure p P] (fun _=>1):=by
  letI:=actualCommonCenterMeasure_probability p P
  apply actualCentralRN_vacuum (F:=F) (actualCommonCenterMeasure p P) p
  · intro A hA
    rw [measureReal_def,actualCommonCenterMeasure_apply _ _ _ hA]
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  · exact actualCommonCentralRN_integrable p P F.vacuum
  · exact actualCommonCentralRN_read p P hDense hGround hTrans F.vacuum

#print axioms XuGap.actualCommonCentralRN_integrable
#print axioms XuGap.actualCommonCentralRN_read
#print axioms XuGap.actualCommonCentralRN_normalized
end XuGap
