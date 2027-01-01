import ActualOldNativePhysicalEndpointMass432
import Mathlib.Analysis.Complex.Exponential
/-! Actual exponential lift profile pays the polynomial length
and external root-transfer moments at every fixed finite order.
A quarter contour rate for weighted endpoint, a quarter for
derivative polynomial, half retained in the actual summable lift
mass. Constants fixed before periods; no artificial volume sum. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

theorem actualOldNativeContourWeightedMoment432(η ρ r:ℝ)(hη:0<η)(hρ:ρ≤η/4)(hr:0≤r)(k:ℕ):
    (1+r)^k*Real.exp (ρ*r)*Real.exp (-η*r)≤
      (k.factorial:ℝ)/(η/4)^k*Real.exp (η/4)*Real.exp (-(η/2)*r):=by
  let ζ:=η/4
  have hζ:0<ζ:=by unfold ζ;positivity
  have hf:0<(k.factorial:ℝ):=by positivity
  have ht:0<ζ^k:=pow_pos hζ _
  have h:=Real.pow_div_factorial_le_exp (x:=ζ*(1+r)) (by positivity) k
  have hh:(ζ*(1+r))^k≤Real.exp (ζ*(1+r))*(k.factorial:ℝ):=(div_le_iff₀ hf).mp h
  rw [mul_pow] at hh
  have hp:(1+r)^k≤(k.factorial:ℝ)/ζ^k*Real.exp (ζ*(1+r)):=by
    have h1:(1+r)^k≤(Real.exp (ζ*(1+r))*(k.factorial:ℝ))/ζ^k:=
      (le_div_iff₀ ht).mpr (by simpa [mul_comm] using hh)
    convert h1 using 1 <;> ring
  calc
    _≤((k.factorial:ℝ)/ζ^k*Real.exp (ζ*(1+r)))*Real.exp (ρ*r)*Real.exp (-η*r):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _=(k.factorial:ℝ)/ζ^k*Real.exp (ζ*(1+r)+ρ*r-η*r):=by
      rw [mul_assoc,mul_assoc,←Real.exp_add,←Real.exp_add]
      congr 2 <;> ring
    _≤(k.factorial:ℝ)/ζ^k*Real.exp (ζ-(η/2)*r):=by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      unfold ζ at *
      nlinarith [mul_le_mul_of_nonneg_right hρ hr]
    _=_:=by unfold ζ;rw [mul_assoc,←Real.exp_add];congr 2;ring

theorem actualOldNativeContourWeightedRootMoment432(η ρ r:ℝ)(hη:0<η)(hρ:ρ≤η/4)
    (hr:0≤r)(k P:ℕ):
    (1+r)^k*((1+r)^P)^k*Real.exp (ρ*r)*Real.exp (-η*r)≤
      ((k+P*k).factorial:ℝ)/(η/4)^(k+P*k)*Real.exp (η/4)*Real.exp (-(η/2)*r):=by
  rw [←pow_mul,←pow_add]
  exact actualOldNativeContourWeightedMoment432 η ρ r hη hρ hr (k+P*k)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeContourWeightedMoment432
#print axioms Step17Source.Occupied.Marked.actualOldNativeContourWeightedRootMoment432
