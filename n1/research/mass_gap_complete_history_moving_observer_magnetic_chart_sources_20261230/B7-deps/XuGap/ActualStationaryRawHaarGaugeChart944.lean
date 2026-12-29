import XuGap.OriginalNativeCommonLiftHaar944
import XuGap.OriginalNativeRawLinkMarginal944

/-! Actual raw original local link cylinder with differing endpoint
gauge charts. Exact same normalized Haar and original bond density;
the observer is transformed on the complete retained coordinates.
No signed/conditioned interacting measure independence. -/
namespace XuGap.ActualStationaryRawHaarGaugeChart944
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
noncomputable section
variable {I:Type} [Fintype I]

def gaugeEquiv (g h:I→SU2):(I→SU2)≃ᵐ(I→SU2):=
  MeasurableEquiv.piCongrRight fun i=>
    (MeasurableEquiv.mulLeft (g i)).trans (MeasurableEquiv.mulRight (h i)⁻¹)

omit [Fintype I] in
theorem gaugeEquiv_read (g h v:I→SU2) (i:I):
    gaugeEquiv g h v i=g i*v i*(h i)⁻¹:=rfl

theorem gaugeEquiv_preserving (g h:I→SU2):
    MeasurePreserving (gaugeEquiv g h)
      (Measure.pi fun _ :I=>gaugeHaar) (Measure.pi fun _ :I=>gaugeHaar):=by
  change MeasurePreserving (fun U:I→SU2=>fun i=>g i*U i*(h i)⁻¹) _ _
  exact originalNativeCommonLiftRosterHaar944 g h

theorem rawGaugeDensity (y:ℝ) (g h q v:I→SU2):
    originalRawRosterDensity944 y (gaugeEquiv g h q) (gaugeEquiv g h v)=
      originalRawRosterDensity944 y q v:=by
  unfold originalRawRosterDensity944
  apply Finset.prod_congr rfl
  intro i _
  simp only [gaugeEquiv_read]
  exact originalNativeBondGauge944 y (g i) (h i) (q i) (v i)

theorem rawGaugeRead (y:ℝ) (g h q:I→SU2) (f f':(I→SU2)→ℂ)
    (hf:∀ v,f v=f' (gaugeEquiv g h v)):
    (∫ v,f v*(originalRawRosterDensity944 y q v:ℂ) ∂(Measure.pi fun _ :I=>gaugeHaar))=
      ∫ v,f' v*(originalRawRosterDensity944 y (gaugeEquiv g h q) v:ℂ) ∂(Measure.pi fun _ :I=>gaugeHaar):=by
  calc
    _=∫ v,f' (gaugeEquiv g h v)*
      (originalRawRosterDensity944 y (gaugeEquiv g h q) (gaugeEquiv g h v):ℂ) ∂(Measure.pi fun _ :I=>gaugeHaar):=by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun v=>by simp only [←hf v,rawGaugeDensity])
    _=_:=(gaugeEquiv_preserving g h).integral_comp' (fun v=>f' v*(originalRawRosterDensity944 y (gaugeEquiv g h q) v:ℂ))

end
end XuGap.ActualStationaryRawHaarGaugeChart944
#print axioms XuGap.ActualStationaryRawHaarGaugeChart944.gaugeEquiv_preserving
#print axioms XuGap.ActualStationaryRawHaarGaugeChart944.rawGaugeDensity
#print axioms XuGap.ActualStationaryRawHaarGaugeChart944.rawGaugeRead
