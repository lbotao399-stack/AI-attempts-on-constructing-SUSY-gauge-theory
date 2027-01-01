import ActualOldReverseOptionalShortAnalyticMeasurable432
import ActualOldRegisteredAnalyticSixRowsMeasurable432

/-! Actual short analytical row exponent Borel on its larger
true protector. Use the SAME analytic numerical source
instead of forcing equality to the clipped raw row.
The only extension is Q on the genuine complete local
unique-minimum hull; off hull the outer profile is zero.
No change to actual algebra or selected role. -/
namespace Step17Source.Occupied.Marked
open XuGap ActualSixPhysicalRows851 ActualEnergyOccurrence851
  ActualPhysicalRowPriceBinding851
open MeasureTheory Set
open scoped BigOperators
noncomputable section
variable {Z F B C K H:Type}[MeasurableSpace Z]
  [Fintype F][Fintype B][Fintype C][Fintype K][Fintype H][DecidableEq C]
variable (Dext Dg:Z→H→Rows F B C K)(w:H→ℝ)(selected:H→InputRow F B→Bool)
variable (cur:Z→H→InputRow F B→ℝ)

theorem actualOldAnalyticPairedRowExtensionMeasurable432
    (hr:∀h p,Measurable (fun z=>actualOldAnalyticRawValue432 (Dext z h) p))
    (hc:∀h a,Measurable (fun z=>cur z h a))
    (h:H)(p:RawRow F B C K):
    Measurable (fun z=>actualOldAnalyticPairedRawEnergy432 (Dext z) w selected (cur z) h p):=by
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

/-- Actual same numerical row receipt on the protector:
the measurable Q extension equals original analytic Q on
every complete actual used predictor key of this row,
without needing equality on unqueried remote bonds.
Original analytic row then equal by literal reads.
This is NOT equality to clipped physical rawValue. -/
theorem actualOldProtectedShortAnalyticExponentMeasurable432
    (β:ℂ)(outer:Z→ℝ)(ho:Measurable outer)
    (hr:∀h p,Measurable (fun z=>actualOldAnalyticRawValue432 (Dext z h) p))
    (hc:∀h a,Measurable (fun z=>cur z h a))
    (h:H)(p:RawRow F B C K)
    (hRead:∀z,outer z≠0→
      actualOldAnalyticRawValue432 (Dg z h) p=actualOldAnalyticRawValue432 (Dext z h) p):
    Measurable (fun z=>if outer z=0 then 0 else
      actualOldShortAnalyticGroupedExponent432 (Dg z) w selected (cur z) β (outer z) h p):=by
  have he:(fun z=>if outer z=0 then 0 else
      actualOldShortAnalyticGroupedExponent432 (Dg z) w selected (cur z) β (outer z) h p)=
      (fun z=> -β*(outer z:ℂ)*
        (actualOldAnalyticPairedRawEnergy432 (Dext z) w selected (cur z) h p:ℂ)):=by
    funext z
    by_cases hz:outer z=0
    · simp [hz]
    · simp only [hz,if_false,actualOldShortAnalyticGroupedExponent432]
      rcases p with p|b|q <;> simp [actualOldAnalyticPairedRawEnergy432,hRead z hz]
  rw [he]
  exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp ho)).mul
    (Complex.continuous_ofReal.measurable.comp
      (actualOldAnalyticPairedRowExtensionMeasurable432 Dext w selected cur hr hc h p))

end
end Step17Source.Occupied.Marked
