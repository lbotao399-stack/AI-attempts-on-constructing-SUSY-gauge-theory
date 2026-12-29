import XuGap.ActualStationaryNativeRawLikelihood948
import XuGap.OriginalNativeRawLinkMarginal944

/-! Exact actual retained physical roster likelihood. This is the same
original per-R Haar product, not an independent replacement tag law. -/
noncomputable section
namespace XuGap.ActualStationaryRawRosterLikelihood948
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
open XuGap.ActualStationaryNativeRawLikelihood948
variable {K:Type*}[Fintype K]

def rosterLikelihood (y δ:ℝ)(Q V:K→SU2):ℝ:=
    ∏ k:K,likelihood y δ (Q k) (V k)

theorem roster_likelihood_density (y δ:ℝ)(hy:0≤y)(hy':0≤y+δ)(Q V:K→SU2):
    originalRawRosterDensity944 y Q V*rosterLikelihood y δ Q V=
      originalRawRosterDensity944 (y+δ) Q V:=by
  unfold originalRawRosterDensity944 rosterLikelihood
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  exact density_likelihood y δ hy hy' (Q k) (V k)

theorem roster_likelihood_mean (y δ:ℝ)(hy:0≤y)(hy':0≤y+δ)(Q:K→SU2):
    (∫ V:K→SU2,originalRawRosterDensity944 y Q V*rosterLikelihood y δ Q V
      ∂(Measure.pi fun _ :K=>gaugeHaar))=1:=by
  simp_rw [roster_likelihood_density y δ hy hy' Q]
  exact originalRawRosterUnit944 _ hy' Q

theorem roster_likelihood_second (y δ:ℝ)(hy:0≤y)(hy':0≤y+δ)(hy'':0≤y+2*δ)(Q:K→SU2):
    (∫ V:K→SU2,originalRawRosterDensity944 y Q V*(rosterLikelihood y δ Q V)^2
      ∂(Measure.pi fun _ :K=>gaugeHaar))=
      (originalNativeBondZ944 (y+2*δ)*originalNativeBondZ944 y/
        (originalNativeBondZ944 (y+δ))^2)^(Fintype.card K):=by
  letI:MeasureSpace SU2:={toMeasurableSpace:=inferInstance,volume:=gaugeHaar}
  letI:IsProbabilityMeasure (volume:Measure SU2):=by change IsProbabilityMeasure gaugeHaar; infer_instance
  have h (V:K→SU2):originalRawRosterDensity944 y Q V*(rosterLikelihood y δ Q V)^2=
      ∏ k:K,originalNativeBondDensity944 y (Q k) (V k)*(likelihood y δ (Q k) (V k))^2:=by
    unfold originalRawRosterDensity944 rosterLikelihood
    rw [pow_two,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    ring
  simp_rw [h]
  let f (k:K)(v:SU2):ℝ:=originalNativeBondDensity944 y (Q k) v*(likelihood y δ (Q k) v)^2
  change (∫ V:K→SU2,∏ k:K,f k (V k))=_
  rw [integral_fintype_prod_eq_prod]
  change (∏ k:K,∫ v:SU2,originalNativeBondDensity944 y (Q k) v*(likelihood y δ (Q k) v)^2 ∂gaugeHaar)=_
  simp_rw [likelihood_second y δ hy hy' hy'']
  simp [div_pow]

end XuGap.ActualStationaryRawRosterLikelihood948
end
#print axioms XuGap.ActualStationaryRawRosterLikelihood948.roster_likelihood_density
#print axioms XuGap.ActualStationaryRawRosterLikelihood948.roster_likelihood_mean
#print axioms XuGap.ActualStationaryRawRosterLikelihood948.roster_likelihood_second
