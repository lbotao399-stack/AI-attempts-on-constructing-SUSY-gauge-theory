import ExactContacts.PackingIntegral

/-!
# Removing the volume cost by the tangent inequality for the exponential
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature
attribute [local instance] Radial.linkProb
variable {L t C : ℝ} {K : ℕ}

theorem exponential_mean (b : Geometry) (β u : ℝ) {f : Config b.n → ℝ} (c : Continuous f)
    (e : (∫ U, Real.exp (f U) * weight false β U ∂linkMeasure b.n) ≤
      Real.exp u * mass false b.n β) :
    (∫ U, f U * weight false β U ∂linkMeasure b.n) ≤ u * mass false b.n β := by
  have a := weight_int b false β
  have v := (c.mul (weight_continuous b false β)).integrable_of_hasCompactSupport
    (μ:=linkMeasure b.n) (HasCompactSupport.of_compactSpace _)
  have y := (c.rexp.mul (weight_continuous b false β)).integrable_of_hasCompactSupport
    (μ:=linkMeasure b.n) (HasCompactSupport.of_compactSpace _)
  have r := integral_mono (v.add (a.const_mul (1-u))) (y.const_mul (Real.exp (-u)))
    (fun U => show f U*weight false β U+(1-u)*weight false β U ≤
      Real.exp (-u)*(Real.exp (f U)*weight false β U) by
        rw [←add_mul,←mul_assoc,←Real.exp_add]
        apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _ _)
        linarith only [Real.add_one_le_exp (-u+f U)])
  simp only [Pi.add_apply] at r
  rw [integral_add v (a.const_mul _),integral_const_mul,weight_mass b,integral_const_mul] at r
  have s := r.trans (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le)
  rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at s
  linarith only [s]

def chargeCost (K : ℕ) (C : ℝ) := 2+((K:ℝ)^2+1)*C

theorem total_charge {m v : ℕ} (p : 1 ≤ C) (h : v ≤ m*(K^2+1)) :
    2^m*C^v ≤ Real.exp (m*chargeCost K C) := by
  have q := pow_le_pow_right₀ p h
  refine (mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ 2^m)).trans ?_
  have y : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith only [Real.add_one_le_exp x]
  have a := zero_le_one.trans p
  refine (mul_le_mul (pow_le_pow_left₀ (by norm_num) (y 2) m)
    (pow_le_pow_left₀ a (y C) (m*(K^2+1))) (by positivity) (by positivity)).trans_eq ?_
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
  unfold chargeCost
  push_cast
  ring_nf

end ExactContacts.Fluctuation
