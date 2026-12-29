import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace XuGap.NativeSchwartz

/-- Actual low physical three-momentum phase volume contributes R*(R E0)^5.
This is dominated by the high-energy filtered rate for p≥2. -/
theorem originalU11ChargePhaseBudget851 {R p C : ℝ} (hR:1≤R)
    (hp:2≤p) (hC:0≤C):
    C*R*(R*R^(-p))^5 ≤ C*R^(1-2*p) := by
  have hr:0<R:=zero_lt_one.trans_le hR
  have e : R*(R*R^(-p))^5=R^(6-5*p) := by
    calc
      _=R^(1:ℝ)*(R^(1:ℝ)*R^(-p))^5:=by rw [Real.rpow_one]
      _=R^(6-5*p):=by
        rw [← Real.rpow_add hr,←Real.rpow_mul_natCast hr.le,←Real.rpow_add hr]
        congr 1
        norm_num
        ring
  rw [mul_assoc,e]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) hC

theorem originalU11ChargeVacuumBudget851 {R p C D X:ℝ} (hR:1≤R)
    (hp:2≤p) (hC:0≤C) (hD:0≤D) (_hX:0≤X)
    (h:X^2≤C*R^(1-2*p)+D*R*(R*R^(-p))^5):
    X≤Real.sqrt (C+D)*R^(1/2-p) := by
  have hr:0<R:=zero_lt_one.trans_le hR
  have h0 := h.trans (add_le_add_left (originalU11ChargePhaseBudget851 hR hp hD) _)
  rw [←add_mul] at h0
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (add_nonneg hC hD),←Real.rpow_mul_natCast hr.le]
  convert h0 using 3; ring

#print axioms originalU11ChargePhaseBudget851
#print axioms originalU11ChargeVacuumBudget851
end XuGap.NativeSchwartz
