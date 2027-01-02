import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
/-! The actual inverse root-count polynomial is paid by the same
rare exponential reserve. Fixed before periods, not a replacement
of original physical root cardinal. -/
namespace Step17Source.Occupied.Marked
open Filter
open scoped Topology
noncomputable section
theorem actualOldNativeRatioCoverPolynomialReserve432(c M:ℝ)(hc:0<c)(hM:0≤M):
    ∃r0:ℝ,∀r:ℝ,r0≤r→M*(r+1)^4*Real.exp (-c*r)≤Real.exp (-(c/2)*r):=by
  have hlim:Tendsto (fun r:ℝ=>(16*M)*r^4*Real.exp (-(c/2)*r)) atTop (𝓝 0):=by
    have h:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (c/2) (by positivity)
    have hh:=h.const_mul (16*M)
    simpa [Real.rpow_natCast,mul_assoc] using hh
  have hev:∀ᶠr:ℝ in atTop,(16*M)*r^4*Real.exp (-(c/2)*r)<1:=hlim.eventually (gt_mem_nhds (by norm_num: (0:ℝ)<1))
  obtain ⟨R,hR⟩:=eventually_atTop.1 hev
  refine ⟨max 1 R,?_⟩
  intro r hr
  have hr1:1≤r:=(le_max_left _ _).trans hr
  have hpow:(r+1)^4≤16*r^4:=by
    have h:=pow_le_pow_left₀ (show 0≤r+1 by linarith) (show r+1≤2*r by linarith) 4
    exact h.trans_eq (by ring)
  have hpre:M*(r+1)^4*Real.exp (-(c/2)*r)≤1:=by
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM) (Real.exp_nonneg (-(c/2)*r))
    exact (h.trans_eq (by ring)).trans (hR r ((le_max_right _ _).trans hr)).le
  calc
    _=(M*(r+1)^4*Real.exp (-(c/2)*r))*Real.exp (-(c/2)*r):=by
      rw [mul_assoc (M*(r+1)^4),←Real.exp_add]
      congr 2
      ring
    _≤_:=by simpa using mul_le_mul_of_nonneg_right hpre (Real.exp_nonneg (-(c/2)*r))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioCoverPolynomialReserve432
