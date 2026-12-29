import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
namespace XuGap.NativeStationaryWindingReserve947
noncomputable section
open Real Filter Topology

/-- Original Stationary winding reserve: after fixed positive
rate a and factor L>3, every fixed polynomial in coarse side is
absorbed by the literal e^{-a(L-3)n} reserve. No uniform claim in
the unchosen rate or block factor. -/
theorem winding_polynomial_tail (a L C ε:ℝ) (p:ℕ)
    (ha:0<a) (hL:3<L) (hC:0≤C) (hε:0<ε):
    ∃ N:ℕ,∀ n≥N,C*(1+(n:ℝ))^p*Real.exp (-a*(L-3)*(n:ℝ))≤ε:=by
  let c:=a*(L-3)
  have hc:0<c:=mul_pos ha (sub_pos.mpr hL)
  have ht:Tendsto (fun x:ℝ=>x^(p:ℝ)*Real.exp (-c*x)) atTop (𝓝 0):=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hc
  have ht':Tendsto (fun n:ℕ=>(n:ℝ)^p*Real.exp (-c*(n:ℝ))) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,Real.rpow_natCast] using ht.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht'':Tendsto (fun n:ℕ=>C*(2:ℝ)^p*((n:ℝ)^p*Real.exp (-c*(n:ℝ)))) atTop (𝓝 0):=by
    simpa only [mul_zero] using tendsto_const_nhds.mul ht'
  obtain ⟨N,hN⟩:=eventually_atTop.mp (ht''.eventually (gt_mem_nhds hε))
  refine ⟨max N 1,?_⟩
  intro n hn
  have hn1:1≤n:=(le_max_right N 1).trans hn
  have hnN:N≤n:=(le_max_left N 1).trans hn
  have hnr:1≤(n:ℝ):=by exact_mod_cast hn1
  have hpow:(1+(n:ℝ))^p≤(2*(n:ℝ))^p:=pow_le_pow_left₀ (by positivity) (by linarith) p
  have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC)
    (Real.exp_nonneg (-c*(n:ℝ)))
  rw [mul_pow] at h
  have he:=hN n hnN
  change C*(2:ℝ)^p*((n:ℝ)^p*Real.exp (-c*(n:ℝ)))<ε at he
  rw [show -a*(L-3)= -c by dsimp [c];ring]
  calc
    _≤C*(2:ℝ)^p*((n:ℝ)^p*Real.exp (-c*(n:ℝ))):=h.trans_eq (by ring)
    _≤ε:=he.le

/-- Winding input radius ≥L n and output ≤3n exactly pay the
claimed exponential ratio, before the fixed polynomial. -/
theorem winding_ratio (a L n m out:ℝ) (ha:0≤a) (hm:L*n≤m) (hout:out≤3*n):
    Real.exp (a*out)/Real.exp (a*m)≤Real.exp (-a*(L-3)*n):=by
  rw [←Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have h:=mul_le_mul_of_nonneg_left (sub_le_sub hout hm) ha
  nlinarith only [h]

end
end XuGap.NativeStationaryWindingReserve947
#print axioms XuGap.NativeStationaryWindingReserve947.winding_polynomial_tail
#print axioms XuGap.NativeStationaryWindingReserve947.winding_ratio
