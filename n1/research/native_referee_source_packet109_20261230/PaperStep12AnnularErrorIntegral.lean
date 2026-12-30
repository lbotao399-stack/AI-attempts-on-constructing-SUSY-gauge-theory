import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Actual integrable remainder in primary November Lemma9.5:
radial error bound r³ r^-4 (r+μ²/r²) = 1+μ²/r³.
On the actual annulus C μ ≤ r ≤ R its integral is uniform in μ,
rather than an unexplained O(1). -/
noncomputable section
open Set intervalIntegral MeasureTheory
namespace Paper.Step12AnnularErrorIntegral

theorem integral_neg_three (a b:ℝ) (ha:0<a) (hb:0<b) :
    ∫ r in a..b,r^(-3:ℤ) = (a⁻¹^2-b⁻¹^2)/2:=by
  rw [integral_zpow (n:=(-3:ℤ)) (Or.inr ⟨by norm_num,notMem_uIcc_of_lt ha hb⟩)]
  norm_num [Int.reduceNeg]
  field_simp [ha.ne',hb.ne']; ring

theorem actual_annular_remainder (C μ R:ℝ) (hC:0<C) (hμ:0<μ) (hR:C*μ≤R) :
    (∫ r in (C*μ)..R,(1+μ^2*r^(-3:ℤ)))≤R+1/(2*C^2):=by
  have ha:0<C*μ:=mul_pos hC hμ
  have hb:0<R:=ha.trans_le hR
  have hpow:IntervalIntegrable (fun r:ℝ=>r^(-3:ℤ)) volume (C*μ) R:=
    intervalIntegrable_zpow (Or.inr (notMem_uIcc_of_lt ha hb))
  rw [integral_add intervalIntegrable_const (hpow.const_mul _),intervalIntegral.integral_const,
    smul_eq_mul,mul_one,intervalIntegral.integral_const_mul,integral_neg_three _ _ ha hb]
  have he:μ^2*(C*μ)⁻¹^2/2=1/(2*C^2):=by field_simp [hC.ne',hμ.ne']
  have hp:0≤μ^2*R⁻¹^2/2:=by positivity
  linarith [he,ha]

end Paper.Step12AnnularErrorIntegral
#print axioms Paper.Step12AnnularErrorIntegral.integral_neg_three
#print axioms Paper.Step12AnnularErrorIntegral.actual_annular_remainder
