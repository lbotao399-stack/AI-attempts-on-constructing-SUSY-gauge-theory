import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
/-! Noncircular actual ratio cover reserve: the support radius can grow
linearly with r while the genuine residual half-weight decays. Choose
alpha with alpha*C1≤sigma/100 before r; do not first fix r and then
change the smallness requirement. -/
namespace Step17Source.Occupied.Marked
noncomputable section
theorem actualOldNativeRatioHalfScalarExact432(B K S σ r:ℝ)(hB:0≤B)(hK:0≤K):
    Real.sqrt (B*(K*(Real.exp (-σ*(r/25))*(B*K))))*S=
      (B*K*S)*Real.exp (-σ*(r/50)):=by
  have h:0≤B*K*Real.exp (-σ*(r/50)):=by positivity
  have he:(B*K*Real.exp (-σ*(r/50)))^2=B*(K*(Real.exp (-σ*(r/25))*(B*K))):=by
    rw [mul_pow,mul_pow,pow_two (Real.exp _),←Real.exp_add]
    have hh:-σ*(r/50)+ -σ*(r/50)=-σ*(r/25):=by ring
    rw [hh]
    ring
  rw [←he,Real.sqrt_sq h]
  ring

theorem actualOldNativeRatioCoupledCoverReserve432
    (B K S σ α C0 C1:ℝ)(hB:0≤B)(hK:0≤K)(hS:0≤S)(hσ:0<σ)
    (hα:0≤α)(hC1:α*C1≤σ/100):
    ∃r0:ℝ,200≤r0∧∀r:ℝ,r0≤r→
      Real.sqrt (B*(K*(Real.exp (-σ*(r/25))*(B*K))))*S*
        Real.exp (α*(C0+C1*r))≤1/2:=by
  let b:=B*K*S*Real.exp (α*C0)
  have hb:0≤b:=by unfold b;positivity
  have hb1:0<2*(b+1):=by linarith
  let r0:=max 200 ((100/σ)*Real.log (2*(b+1)))
  refine ⟨r0,le_max_left _ _,?_⟩
  intro r hr
  have hrp:0≤r:=(by norm_num:0≤(200:ℝ)).trans ((le_max_left _ _).trans hr)
  have hrl:(100/σ)*Real.log (2*(b+1))≤r:=(le_max_right _ _).trans hr
  have hl:Real.log (2*(b+1))≤σ*r/100:=by
    apply (le_div_iff₀ (by norm_num:0<(100:ℝ))).mpr
    have h:=mul_le_mul_of_nonneg_right hrl hσ.le
    have he:(100/σ)*Real.log (2*(b+1))*σ=100*Real.log (2*(b+1)):=by
      field_simp [hσ.ne']
    rw [he] at h
    linarith
  have he:Real.exp (-σ*r/100)≤(2*(b+1))⁻¹:=by
    rw [←Real.exp_log hb1,←Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [actualOldNativeRatioHalfScalarExact432 B K S σ r hB hK]
  calc
    _=b*Real.exp ((-σ/50+α*C1)*r):=by
      unfold b
      rw [show α*(C0+C1*r)=α*C0+(α*C1)*r by ring,Real.exp_add]
      calc
        _=B*K*S*Real.exp (α*C0)*(Real.exp (-σ*(r/50))*Real.exp ((α*C1)*r)):=by ring
        _=_:=by rw [←Real.exp_add];congr 2;ring
    _≤b*Real.exp (-σ*r/100):=mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hC1 hrp])) hb
    _≤b*((2*(b+1))⁻¹):=mul_le_mul_of_nonneg_left he hb
    _≤1/2:=by
      rw [←div_eq_mul_inv]
      apply (div_le_iff₀ hb1).mpr
      linarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioHalfScalarExact432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioCoupledCoverReserve432
