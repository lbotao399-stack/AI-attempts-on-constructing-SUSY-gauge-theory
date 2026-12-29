import Mathlib.Tactic

/-! Original P vs A winding propagation (vacuum energy §1 Eq3).
Same scales, ratio ν_{s+j}≥(L/2)^j ν_s, local amplification
K. Exponential winding wins even with no short zeros in P. -/
namespace XuGap
open scoped BigOperators
noncomputable section

theorem originalWindBernoulli944 (q:ℝ) (hq:1≤q) (j:ℕ):
    1+(j:ℝ)*(q-1)≤q^j:=by
  induction j with
  |zero=>simp
  |succ j ih=>
    rw [Nat.cast_succ,pow_succ]
    have hm:=mul_le_mul_of_nonneg_right ih (by linarith:q≥0)
    have hsq:=sq_nonneg (q-1)
    have hjs:=mul_nonneg (Nat.cast_nonneg j) hsq
    nlinarith only [hm,hjs]

theorem originalHalfGeom944 (N:ℕ):
    ∑ j∈Finset.range N, (1/2:ℝ)^j≤2:=by
  have h:∑ j∈Finset.range N,(1/2:ℝ)^j=2*(1-(1/2:ℝ)^N):=by
    induction N with
    |zero=>simp
    |succ n ih =>rw [Finset.sum_range_succ,ih,pow_succ];ring
  rw [h]
  linarith [pow_nonneg (by norm_num:0≤(1/2:ℝ)) N]

theorem originalPWindRecurrence944 (q x K:ℝ)
    (hq:1≤q) (hx:0≤x) (hK:0≤K)
    (hsmall:K*Real.exp (-2*x*(q-1))≤1/2) (N:ℕ):
    (∑ j∈Finset.range N,K^j*Real.exp (-2*x*q^j))≤2*Real.exp (-2*x):=by
  have hp(j:ℕ):K^j*Real.exp (-2*x*q^j)≤Real.exp (-2*x)*(1/2:ℝ)^j:=by
    have hh:=mul_le_mul_of_nonneg_left (originalWindBernoulli944 q hq j) (by positivity:0≤2*x)
    have he:Real.exp (-2*x*q^j)≤Real.exp (-2*x+(-2*x*(q-1))*(j:ℝ)):=by
      apply Real.exp_le_exp.mpr
      linarith only [hh]
    rw [Real.exp_add, mul_comm (-2*x*(q-1)) (j:ℝ),Real.exp_nat_mul] at he
    refine (mul_le_mul_of_nonneg_left he (pow_nonneg hK _)).trans ?_
    calc
      _=Real.exp (-2*x)*(K*Real.exp (-2*x*(q-1)))^j:=by rw [mul_pow];ring
      _≤_:=mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hK (Real.exp_nonneg _)) hsmall j) (Real.exp_nonneg _)
  calc
    _≤∑ j∈Finset.range N,Real.exp (-2*x)*(1/2:ℝ)^j:=Finset.sum_le_sum fun j _=>hp j
    _≤_:=by rw [←Finset.mul_sum,mul_comm 2]; exact mul_le_mul_of_nonneg_left (originalHalfGeom944 N) (Real.exp_nonneg _)

theorem originalPWindCharged944 (q x K:ℝ)
    (hq:1≤q) (hx:0≤x) (hK:0≤K)
    (hsmall:K*Real.exp (-2*x*(q-1))≤1/2) (hdelay:2≤Real.exp x) (N:ℕ):
    (∑ j∈Finset.range N,K^j*Real.exp (-2*x*q^j))≤Real.exp (-x):=by
  refine (originalPWindRecurrence944 q x K hq hx hK hsmall N).trans ?_
  have hh:=mul_le_mul_of_nonneg_right hdelay (Real.exp_nonneg (-2*x))
  rw [←Real.exp_add] at hh
  simpa only [show x+ -2*x= -x by ring] using hh

#print axioms originalWindBernoulli944
#print axioms originalHalfGeom944
#print axioms originalPWindRecurrence944
#print axioms originalPWindCharged944
end
end XuGap
