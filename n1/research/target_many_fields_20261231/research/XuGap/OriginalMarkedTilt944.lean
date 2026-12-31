import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Original Spin Gaussian §3 ratio/tail charge: the actual real
comparison covariance is common across the selected endpoints.
This file proves the product/eigenvalue scalar bounds even when
endpoints repeat, not the existence of that covariance or its
Gaussian determinant formula. -/
namespace XuGap
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem originalRatioCharge944 {x P:ℝ} (hx:0≤x) (hx1:x≤1) (hP:0≤P) :
    x^2*P*Real.exp (x^2*P)≤x*Real.exp (2*x*P) := by
  have h : x*P≤Real.exp (x*P):=by
    linarith [Real.add_one_le_exp (x*P)]
  have hxP:x^2*P≤x*P:=by nlinarith [mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx1)) hP]
  calc
    _ = x*(x*P)*Real.exp (x^2*P):=by ring
    _ ≤ x*Real.exp (x*P)*Real.exp (x^2*P):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hx) (Real.exp_nonneg _)
    _ = x*Real.exp (x*P+x^2*P):=by rw [Real.exp_add]; ring
    _ ≤ _ :=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx

theorem originalOneTiltEigen944 {u:ℝ} (hu:0≤u) (hu1:u≤1/2) :
    (1-u)^(-(1/2:ℝ))≤Real.exp u := by
  have hp:0<1-u:=by linarith
  have h :=Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have hh:(1-u)⁻¹-1≤2*u := by
    have p: (1-u)⁻¹≤2*u+1 := by
      rw [inv_eq_one_div]
      apply (div_le_iff₀ hp).mpr
      nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)]
    linarith
  rw [Real.rpow_def_of_pos hp]
  exact Real.exp_le_exp.mpr (by linarith)

theorem originalJointTilt944 {ι:Type} [Fintype ι] (u:ι→ℝ)
    (hu:∀ i,0≤u i) (hu1:∀ i,u i≤1/2) {rate:ℝ}
    (htrace:∑ i,u i≤rate) :
    ∏ i,(1-u i)^(-(1/2:ℝ))≤Real.exp rate := by
  classical
  calc
    _≤∏ i,Real.exp (u i) := Finset.prod_le_prod
      (fun i _ => Real.rpow_nonneg (by linarith [hu1 i]) _) (fun i _ =>originalOneTiltEigen944 (hu i) (hu1 i))
    _=Real.exp (∑ i,u i):= (Real.exp_sum _ _).symm
    _≤Real.exp rate:=Real.exp_le_exp.mpr htrace

/-- Exact diagonal budget on actual selected endpoints, allowing
coincident endpoints by their original multiplicity d. -/
theorem originalEndpointTrace944 {ι γ:Type} [Fintype ι] [Fintype γ]
    (diag:ι→ℝ) (d:γ→ι→ℝ) (x:γ→ℝ) {C K:ℝ}
    (hC:0≤C)  (hcd:∀ i,diag i≤C)
    (hd:∀ g i,0≤d g i) (hx:∀ g,0≤x g) (hk:∀ g,∑ i,d g i≤K) :
    ∑ i,diag i*(∑ g,d g i*x g)≤C*K*(∑ g,x g) := by
  classical
  calc
    _≤∑ i,C*(∑ g,d g i*x g):=Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hcd i)
        (Finset.sum_nonneg fun g _ => mul_nonneg (hd g i) (hx g))
    _=C*(∑ g,(∑ i,d g i)*x g):=by
      rw [←Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _≤C*(∑ g,K*x g):=mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun g _=>mul_le_mul_of_nonneg_right (hk g) (hx g)) hC
    _=C*K*(∑ g,x g):=by rw [←Finset.mul_sum,mul_assoc]

#print axioms originalRatioCharge944
#print axioms originalOneTiltEigen944
#print axioms originalJointTilt944
#print axioms originalEndpointTrace944
end XuGap
