import ActualOldReverseOptionalDefaultHaarMeasurable432
import B7ActualOldAnalyticPairedRawEnergy432

/-! Actual short grouped exponent Borel via the true physical
six-row and actual weighted affine sources, not a globally
defined analytic minimizer. Equality is used only on the
nonzero original outer protector, with every original
selector and minimizing-Q germ receipt. Off that support
both exponents vanish. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualPhysicalRowPriceBinding851
open MeasureTheory Set
open scoped BigOperators
noncomputable section
variable {Z F B C K H:Type}[MeasurableSpace Z]
  [Fintype F][Fintype B][Fintype C][Fintype K][Fintype H][DecidableEq C]
variable (D Dg:Z→H→Rows F B C K)(w:H→ℝ)(selected:H→InputRow F B→Bool)
variable (cur mean:Z→H→InputRow F B→ℝ)

theorem actualOldPhysicalPairedRawEnergyMeasurable432
    (hr:∀h p,Measurable (fun z=>rawValue (D z h) p))
    (hc:∀h a,Measurable (fun z=>cur z h a))
    (h:H)(p:RawRow F B C K):
    Measurable (fun z=>actualOldPhysicalPairedRawEnergy432 (D z) w selected (cur z) h p):=by
  have ha(a:InputRow F B):Measurable (fun z=>actualOldAffineNegValue432 selected (cur z) h a):=by
    by_cases hs:selected h a=true
    · simpa [actualOldAffineNegValue432,hs] using ((hc h a).pow 2).neg.div_const (2:ℝ)
    · simp [actualOldAffineNegValue432,hs]
  rcases p with p|b|q
  · exact (measurable_const.mul (hr h (.inl p))).add (Finset.measurable_sum _ (fun i _=>
      Finset.measurable_sum _ (fun c _=>ha (.inl (p,i,c)))))
  · exact (measurable_const.mul (hr h (.inr (.inl b)))).add
      (Finset.measurable_sum _ (fun c _=>ha (.inr (b,c))))
  · exact measurable_const.mul (hr h (.inr (.inr q)))

/-- The actual numerical protected exponent. All raw energy
terms and their genuine paired weighted negative affine
terms come from the same current physical Val. -/
theorem actualOldProtectedShortRawExponentMeasurable432
    (β:ℂ)(outer:Z→ℝ)(ho:Measurable outer)
    (hr:∀h p,Measurable (fun z=>rawValue (D z h) p))
    (hc:∀h a,Measurable (fun z=>cur z h a))
    (h:H)(p:RawRow F B C K)
    (hIntact:∀z,outer z≠0→
      actualOldAnalyticRawValue432 (Dg z h) p=rawValue (D z h) p):
    Measurable (fun z=>if outer z=0 then 0 else
      actualOldShortAnalyticGroupedExponent432 (Dg z) w selected (cur z) β (outer z) h p):=by
  have he:(fun z=>if outer z=0 then 0 else
      actualOldShortAnalyticGroupedExponent432 (Dg z) w selected (cur z) β (outer z) h p)=
      (fun z=> -β*(outer z:ℂ)*
        (actualOldPhysicalPairedRawEnergy432 (D z) w selected (cur z) h p:ℂ)):=by
    funext z
    by_cases hz:outer z=0
    · simp [hz]
    · simp only [hz,if_false,actualOldShortAnalyticGroupedExponent432]
      rcases p with p|b|q <;>
        simp [actualOldAnalyticPairedRawEnergy432,actualOldPhysicalPairedRawEnergy432,hIntact z hz]
  rw [he]
  exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp ho)).mul
    (Complex.continuous_ofReal.measurable.comp
      (actualOldPhysicalPairedRawEnergyMeasurable432 D w selected cur hr hc h p))

theorem actualOldProtectedShortMeanExponentMeasurable432
    (β:ℂ)(outer:Z→ℝ)(ho:Measurable outer)
    (hm:∀h a,Measurable (fun z=>mean z h a))
    (h:H)(a:InputRow F B):
    Measurable (fun z=>if outer z=0 then 0 else
      actualOldShortAnalyticMeanExponent432 selected (mean z) β (outer z) h a):=by
  have he:Measurable (fun z=>actualOldAnalyticMeanEnergy432 selected (mean z) h a):=by
    by_cases hs:selected h a=true
    · simpa [actualOldAnalyticMeanEnergy432,hs] using ((hm h a).pow 2).div_const (2:ℝ)
    · simp [actualOldAnalyticMeanEnergy432,hs]
  exact Measurable.ite (measurableSet_eq ho measurable_const) measurable_const
    ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp ho)).mul
      (Complex.continuous_ofReal.measurable.comp he))

end
end Step17Source.Occupied.Marked
