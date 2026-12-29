import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
namespace XuGap
/-- Actual nonempty labelled blocks, degree d≥1. A single fixed
majorant multiplier B pays all norm bounds, preserving the same
degree-weighted shape and the single τ residual coefficient. -/
theorem actualShortDegreeRescale (M B τ p e s:ℝ) (d:Nat)
    (hM:1≤M) (hB:1≤B) (hτ:0≤τ) (hd:0<d) (hs:0≤s)
    (hp:p+e≤B*M^d) (he:e+s≤τ*(B*M^d)):
    p+e≤(B*M)^d∧e≤τ*((B*M)^d)∧s≤τ*((B*M)^d)-(e) :=by
  have hM0:0≤M:=by linarith
  have hB0:0≤B:=by linarith
  have hpow:B≤B^d:=by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    rw [pow_succ]
    have hk:1≤B^k:=one_le_pow₀ hB
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk hB0
  have hBM:B*M^d≤(B*M)^d:=by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hM0 _)
  have he':e+s≤τ*((B*M)^d):=he.trans (mul_le_mul_of_nonneg_left hBM hτ)
  exact ⟨hp.trans hBM,by linarith,by linarith⟩
#print axioms actualShortDegreeRescale
end XuGap
