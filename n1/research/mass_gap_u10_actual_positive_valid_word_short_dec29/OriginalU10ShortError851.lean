import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology
/-- The exact original Short (9) error on the fixed interior sequence. -/
def originalU10ShortError851 (x:ℝ):ℝ:=Real.exp (-(1+Real.log (Real.log x))^4)
theorem originalU10ShortError_nonneg851 (x:ℝ):0≤originalU10ShortError851 x:=Real.exp_nonneg _
theorem originalU10ShortError_tendsto851 (x:ℕ→ℝ)(hx:Tendsto x atTop atTop):
    Tendsto (fun q=>originalU10ShortError851 (x q)) atTop (𝓝 0):=by
  have hlog:Tendsto (fun q=>Real.log (Real.log (x q))) atTop atTop:=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hx)
  have h1:Tendsto (fun q=>1+Real.log (Real.log (x q))) atTop atTop:=
    tendsto_const_nhds.add_atTop hlog
  have hp:Tendsto (fun q=>(1+Real.log (Real.log (x q)))^4) atTop atTop:=
    tendsto_pow_atTop (by norm_num : (4:ℕ)≠0) |>.comp h1
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)

/-- Fixed-profile Short bound, preserving the common source rather than
choosing a new convergence sequence for each T. -/
theorem originalU10ShortRead_tendsto851 (x u:ℕ→ℝ)(hx:Tendsto x atTop atTop)
    (c C:ℝ)
    (h:∀ᶠ q in atTop,|u q-c|≤C*originalU10ShortError851 (x q)):
    Tendsto u atTop (𝓝 c):=by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he:Tendsto (fun q=>C*originalU10ShortError851 (x q)) atTop (𝓝 0):=by
    simpa using (originalU10ShortError_tendsto851 x hx).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun q=>dist_nonneg) _ he
  filter_upwards [h] with q hq
  simpa only [Real.dist_eq] using hq
#print axioms originalU10ShortError_nonneg851
#print axioms originalU10ShortError_tendsto851
#print axioms originalU10ShortRead_tendsto851
end
end XuGap.NativeSchwartz
