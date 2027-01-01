import OriginalActualGeneratedOwnerMagnitude851
import Mathlib.Tactic

/-! True selected whole owner seeded fixed-degree derivative count
reserve. N is the ACTUAL nativeOwnerCount, not full Γ hull size.
A single positive seed exponent retains the unused fraction after
fixed polynomial y and owner-count costs. -/
namespace XuGap.ActualGeneratedOwnerData851
open NativeSchwartz ActualSeedOwnerCardinality851
noncomputable section
variable {Y Seed:Type}[PseudoMetricSpace Y][Fintype Y][Fintype Seed]

theorem actualOwnerFixedSeedPolynomialReserve432
    (sites:Seed→Finset Y)(r:ℝ)(o:originalFullSeedComponent851 sites r)
    (a S y:ℝ)(q k:ℕ)(ha:0≤a)(hS:0≤S)(hy:1≤y)
    (hN:0<nativeOwnerCount sites r o)
    (hLate:(q:ℝ)*Real.log y+(k:ℝ)≤a*S^2/4):
    y^q*((nativeOwnerCount sites r o:ℝ)+1)^k*
      Real.exp (-(a*S^2*nativeOwnerCount sites r o))≤
      Real.exp (-(3*a*S^2*nativeOwnerCount sites r o/4)):=by
  let N:ℝ:=nativeOwnerCount sites r o
  have hn:1≤N:=by exact_mod_cast Nat.succ_le_of_lt hN
  have hn0:0≤N:=by linarith
  have heN:N+1≤Real.exp N:=Real.add_one_le_exp _
  have hpN:(N+1)^k≤Real.exp ((k:ℝ)*N):=by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) heN k
  have hy0:0<y:=by linarith
  have hpy:y^q=Real.exp ((q:ℝ)*Real.log y):=by
    rw [Real.exp_nat_mul,Real.exp_log hy0]
  have hspend:(q:ℝ)*Real.log y+(k:ℝ)*N≤a*S^2*N/4:=by
    have hq:0≤(q:ℝ)*Real.log y:=mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hy)
    have hqN:=mul_le_mul_of_nonneg_left hn hq
    have hl:=mul_le_mul_of_nonneg_right hLate hn0
    nlinarith only [hqN,hl]
  change y^q*(N+1)^k*Real.exp (-(a*S^2*N))≤Real.exp (-(3*a*S^2*N/4))
  calc
    _≤Real.exp ((q:ℝ)*Real.log y)*Real.exp ((k:ℝ)*N)*Real.exp (-(a*S^2*N)):=by
      rw [←hpy]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpN (by positivity)) (Real.exp_nonneg _)
    _≤_:=by
      rw [←Real.exp_add,←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

end
end XuGap.ActualGeneratedOwnerData851
#print axioms XuGap.ActualGeneratedOwnerData851.actualOwnerFixedSeedPolynomialReserve432
