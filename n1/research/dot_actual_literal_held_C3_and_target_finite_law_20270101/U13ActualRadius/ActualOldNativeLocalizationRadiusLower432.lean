import ActualOldNativeLocalLikelihoodScale432
/-! Paper §7.2 cover radius is chosen comparable to log(gbar^-2)^2.
The exact positive lower comparison gives the eventual lower
radius, independently of the earlier upper comparison. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Filter Topology
theorem actualOldNativeLocalizationRadiusLower432(r:ℝ→ℝ)(c:ℝ)(hc:0<c)
    (hr:∀ᶠ x in 𝓝[>] (0:ℝ),c*(Real.log (x^(-2:ℝ)))^2≤r x):
    Tendsto r (𝓝[>] 0) atTop:=by
  have hv:=actualOldNativeAffectedLogCoordinate432
  apply tendsto_atTop.2
  intro b
  filter_upwards [hr,hv.eventually_ge_atTop (max 1 (b/c))] with x hcx hx
  have h1:1≤Real.log (x^(-2:ℝ)):=(le_max_left _ _).trans hx
  have hb:b/c≤Real.log (x^(-2:ℝ)):=(le_max_right _ _).trans hx
  have hv0:0≤Real.log (x^(-2:ℝ)):=by linarith
  have h2:Real.log (x^(-2:ℝ))≤(Real.log (x^(-2:ℝ)))^2:=by
    nlinarith [mul_nonneg hv0 (sub_nonneg.mpr h1)]
  exact ((div_le_iff₀ hc).mp (hb.trans h2) |>.trans_eq (by ring)).trans hcx
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalizationRadiusLower432
