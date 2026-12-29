import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
noncomputable section
open Filter Topology
namespace XuGap
/-- Original delayed plateau x-variable: y=1+loglog x and
t=exp((y-1)^2 - 1/2 exp(y-1)). Any fixed C y^9 logarithmic
prefactor from the true 3K-step (21)-(22) majorant is paid by t,
with the exact original ε³ target, for y→∞. -/
theorem actualShortPlateauRate (C:ℝ):
    ∀ᶠ y:ℝ in atTop,
      Real.exp (C*y^9+(y-1)^2- (1/2:ℝ)*Real.exp (y-1))≤Real.exp (-3*y^4):=by
  have hD:=Real.tendsto_exp_div_pow_atTop 9
  filter_upwards [eventually_ge_atTop (1:ℝ),
    hD.eventually_ge_atTop (2*Real.exp 1*(C+4))] with y hy hExp
  have hy9:0<y^9:=pow_pos (by linarith) _
  have hE:2*Real.exp 1*(C+4)*y^9≤Real.exp y:=(le_div_iff₀ hy9).mp hExp
  have hEq:Real.exp y=Real.exp (y-1)*Real.exp 1:=by rw [←Real.exp_add]; congr 1;ring
  rw [hEq] at hE
  have hE':2*(C+4)*y^9≤Real.exp (y-1):=by
    refine (mul_le_mul_right (Real.exp_pos 1)).mp ?_
    convert hE using 1; ring
  have h4:y^4≤y^9:=pow_le_pow_right₀ hy (by decide)
  have h2:(y-1)^2≤y^4:=by
    have hY2:1≤y^2:=one_le_pow₀ hy
    have h0:0≤y^2:=sq_nonneg y
    have hA:y^2≤y^4:=by
      rw [show (4:Nat)=2+2 by decide,pow_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hY2 h0
    nlinarith
  apply Real.exp_le_exp.mpr
  nlinarith
#print axioms actualShortPlateauRate
end XuGap
