import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Complete original radius exponential reserve pays any fixed
polynomial derivative occurrence price. No volume or per-step
path-count inflation. -/
noncomputable section
namespace XuGap.ActualStationaryPolynomialReserve948

theorem polynomial_reserve (m:ℕ) (hm:0<m) (δ r:ℝ) (hδ:0<δ) (hr:0≤r):
    (1+r)^m≤(1+(m:ℝ)/δ)^m*Real.exp (δ*r):=by
  let ε:=δ/(m:ℝ)
  have hm':0<(m:ℝ):=by exact_mod_cast hm
  have he:0<ε:=div_pos hδ hm'
  have h0:1≤Real.exp (ε*r):=Real.one_le_exp (mul_nonneg he.le hr)
  have h1:ε*r≤Real.exp (ε*r):=by linarith [Real.add_one_le_exp (ε*r)]
  have h2:r≤ε⁻¹*Real.exp (ε*r):=by
    have h:=mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr he.le)
    rwa [←mul_assoc,inv_mul_cancel₀ he.ne',one_mul] at h
  have h3:1+r≤(1+ε⁻¹)*Real.exp (ε*r):=by linarith [add_le_add h0 h2]
  have hp:=pow_le_pow_left₀ (by linarith:0≤1+r) h3 m
  rw [mul_pow,←Real.exp_nat_mul] at hp
  have hε:ε⁻¹=(m:ℝ)/δ:=by simp [ε,inv_div]
  have hmul:(m:ℝ)*(ε*r)=δ*r:=by dsimp [ε]; field_simp
  rwa [hε,hmul] at hp

theorem weighted_polynomial_reserve (m:ℕ) (hm:0<m) (a b r c:ℝ) (hab:a<b) (hr:0≤r) (hc:0≤c):
    c*(1+r)^m*Real.exp (a*r)≤(1+(m:ℝ)/(b-a))^m*(c*Real.exp (b*r)):=by
  have hh:=polynomial_reserve m hm (b-a) r (sub_pos.mpr hab) hr
  have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hc) (Real.exp_nonneg (a*r))
  refine h.trans_eq ?_
  calc
    _=(1+(m:ℝ)/(b-a))^m*(c*(Real.exp ((b-a)*r)*Real.exp (a*r))):=by ring
    _=_:=by rw [←Real.exp_add,show (b-a)*r+a*r=b*r by ring]

end XuGap.ActualStationaryPolynomialReserve948
end
#print axioms XuGap.ActualStationaryPolynomialReserve948.polynomial_reserve
#print axioms XuGap.ActualStationaryPolynomialReserve948.weighted_polynomial_reserve
