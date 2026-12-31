import ActualOldOriginalPhysicalFieldWordMove432

/-! Exact full normalized original source functional symmetry
for each physical all-AP generator, including arbitrary
fixed complex sharp marker polynomial. No covariance
assumed of arbitrary q; actual ordered row transform
explicitly required on the same native field. Source-only. -/
namespace XuGap
noncomputable section
open MeasureTheory ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations

def actualOldSharpComplexPhysicalNumerator432
    (r:ActualU1FiniteRegulator)(q:ActualU1FiniteSourceRequest r)(η:ℝ)(z:ℂ):ℂ:=
  actualOldSharpComplexIntegral432 η
    (fun U:r.gaugeConfig=>(gaugeDensity r.beta U:ℂ)*fieldWord U masslessTuning q.degree (q.rows U)) z

def actualOldSharpComplexPhysicalFunctional432
    (r:ActualU1FiniteRegulator)(q:ActualU1FiniteSourceRequest r)(η:ℝ)(z:ℂ):ℂ:=
  actualOldSharpComplexPhysicalNumerator432 r q η z/
    actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) z

theorem actualOldSharpComplexPhysicalNumeratorMove432(r:ActualU1FiniteRegulator)
    (q q':ActualU1FiniteSourceRequest r)(η:ℝ)(z:ℂ)(g:Symmetry r.geometry.n)
    (hdeg:q'.degree=q.degree)
    (hRows:∀U:r.gaugeConfig,
      (fun j:Fin q.degree=>q'.rows (g.move U) (Fin.cast hdeg.symm j))=
        actualOldSourceRowsMove432 g (q.rows U))
    (hCount:∀U:r.gaugeConfig,actualOldSharpCount432 η (g.move U)=actualOldSharpCount432 η U):
    actualOldSharpComplexPhysicalNumerator432 r q' η z=
      actualOldSharpComplexPhysicalNumerator432 r q η z:=by
  unfold actualOldSharpComplexPhysicalNumerator432 actualOldSharpComplexIntegral432
  rw [←g.law (fun U=>(gaugeDensity r.beta U:ℂ)*
    fieldWord U masslessTuning q'.degree (q'.rows U)*z^(actualOldSharpCount432 η U).val)]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [g.density,hCount]
  have hw:fieldWord (g.move U) masslessTuning q'.degree (q'.rows (g.move U))=
      fieldWord U masslessTuning q.degree (q.rows U):=by
    cases hdeg
    simpa only [Fin.cast_eq_self] using
      (congrArg (fieldWord (g.move U) masslessTuning q.degree) (hRows U)).trans
        (actualOldFieldWordMove432 r g U masslessTuning q.degree (q.rows U))
  rw [hw]

theorem actualOldSharpComplexPhysicalFunctionalMove432(r:ActualU1FiniteRegulator)
    (q q':ActualU1FiniteSourceRequest r)(η:ℝ)(z:ℂ)(g:Symmetry r.geometry.n)
    (hdeg:q'.degree=q.degree)
    (hRows:∀U:r.gaugeConfig,
      (fun j:Fin q.degree=>q'.rows (g.move U) (Fin.cast hdeg.symm j))=
        actualOldSourceRowsMove432 g (q.rows U))
    (hCount:∀U:r.gaugeConfig,actualOldSharpCount432 η (g.move U)=actualOldSharpCount432 η U):
    actualOldSharpComplexPhysicalFunctional432 r q' η z=
      actualOldSharpComplexPhysicalFunctional432 r q η z:=by
  unfold actualOldSharpComplexPhysicalFunctional432
  rw [actualOldSharpComplexPhysicalNumeratorMove432 r q q' η z g hdeg hRows hCount]

theorem actualOldSharpPhysicalFunctionalLiteral432
    (r:ActualU1FiniteRegulator)(q:ActualU1FiniteSourceRequest r)(η z:ℝ):
    actualOldSharpComplexPhysicalFunctional432 r q η (z:ℂ)=
      actualU01SharpCutoffFunctional432 r q η z:=by
  unfold actualOldSharpComplexPhysicalFunctional432 actualOldSharpComplexPhysicalNumerator432
    actualU01SharpCutoffFunctional432 actualU01SharpCutoffNumerator432
    actualU01SharpCutoffVacuum432 actualOldSharpComplexIntegral432 actualU01SharpVacuumDensity432
  simp only [actualOldSharpWeightFailedCount432,actualOldSharpCount432,Complex.ofReal_pow]

end
end XuGap
