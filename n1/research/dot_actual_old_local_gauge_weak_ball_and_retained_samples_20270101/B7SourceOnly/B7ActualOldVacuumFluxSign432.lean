import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Original OA vacuum sign (16)-(20) arithmetic receiver. The same
actual limit current, normalized flux balance and error bound are genuine. -/
noncomputable section
namespace B7ActualOldVacuumSign
open Filter Topology

theorem flux_sign (m a:ℝ)(ha:0<a)(A E:ℕ→ℝ)
    (hPos:∀R,0≤A R)
    (hFlux:∀R,2*A R≤ -2*m+E R)
    (hE:Tendsto E atTop (𝓝 0)):
    0≤ -(m/a):=by
  have h:∀R,0≤ -2*m+E R:=fun R=>(mul_nonneg (by norm_num : (0:ℝ)≤2) (hPos R)).trans (hFlux R)
  have hh:Tendsto (fun R=> -2*m+E R) atTop (𝓝 (-2*m+0)):=tendsto_const_nhds.add hE
  have h0:=ge_of_tendsto hh (Eventually.of_forall h)
  have hm:m≤0:=by linarith
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hm ha.le)

theorem no_negative_subsequence (e:ℕ→ℝ)(ε m a:ℝ)(hε:0<ε)(ha:0<a)
    (hm:m≤0)(hs:∀n,e n≤-ε)
    (h:Tendsto e atTop (𝓝 (-(m/a)))):False:=by
  have h1:=le_of_tendsto h (Eventually.of_forall hs)
  have h2:0≤ -(m/a):=neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hm ha.le)
  linarith

end B7ActualOldVacuumSign
