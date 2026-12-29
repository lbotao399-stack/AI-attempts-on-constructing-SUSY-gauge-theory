import XuGap.ActualCommonRNBoundedSlabShort
noncomputable section
open Filter Topology Real
namespace XuGap
/-- Original Short §6 End estimate on plateau variable y=1+log log x_q.
Here m=log M_{0,q}, t=K log L. The explicit sufficient inequalities
hold eventually on the original schedule: m grows at the x_q scale,
K≥y^5, and log L≥log 2. -/
theorem actualOriginalShortEndRate (y C m t:ℝ)
    (hy:0≤y) (hC:0≤C)
    (hm:C*y^3+2*y^4≤(14/5:ℝ)*m)
    (ht:C*y^3+2*y^4≤t/20)
    (hsmall:3≤Real.exp (y^4-y^3*C)):
    Real.exp (C*y^3)*(Real.exp (-(14/5:ℝ)*m)+Real.exp (-t/20)+Real.exp (-2*y^4))
      ≤Real.exp (-y^4):=by
  have h1:Real.exp (C*y^3-(14/5:ℝ)*m)≤Real.exp (-2*y^4):=
    Real.exp_le_exp.mpr (by linarith)
  have h2:Real.exp (C*y^3-t/20)≤Real.exp (-2*y^4):=
    Real.exp_le_exp.mpr (by linarith)
  have h3:Real.exp (-2*y^4)≤Real.exp (C*y^3-2*y^4):=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hC (pow_nonneg hy 3)])
  have hsum:Real.exp (C*y^3-(14/5:ℝ)*m)+Real.exp (C*y^3-t/20)+Real.exp (C*y^3-2*y^4)
    ≤3*Real.exp (C*y^3-2*y^4):=by linarith
  rw [mul_add,mul_add,←Real.exp_add,←Real.exp_add,←Real.exp_add]
  have hrewrite: C*y^3+ -(14/5:ℝ)*m=C*y^3-(14/5:ℝ)*m:=by ring
  rw [hrewrite,show C*y^3+ -t/20=C*y^3-t/20 by ring,
    show C*y^3+-2*y^4=C*y^3-2*y^4 by ring]
  refine hsum.trans ?_
  calc
    _≤Real.exp (y^4-y^3*C)*Real.exp (C*y^3-2*y^4):=
      mul_le_mul_of_nonneg_right hsmall (Real.exp_nonneg _)
    _=Real.exp (-y^4):=by rw [←Real.exp_add]; congr 1; ring
#print axioms actualOriginalShortEndRate
end XuGap
