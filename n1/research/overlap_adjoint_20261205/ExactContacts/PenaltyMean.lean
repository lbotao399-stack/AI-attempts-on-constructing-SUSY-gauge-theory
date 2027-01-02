import ExactContacts.LocalReach

/-!
# Paying for the penalty by its mean under the interacting law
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
variable {t L C : ℝ} {K : ℕ}

omit [NeZero n] in
theorem damp_cost {P : Config n → ℝ} (y : ∀ U, 0 ≤ P U)
    (F : Config n → ℂ) (w : 0 ≤ t) (U : Config n) :
    damp t (F U) ≤ damp 1 (cost F P t U) + P U := by
  have u := y U
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-P U)) (damp_nonneg t (F U))
  have b := mul_le_mul_of_nonneg_left (damp_le w (F U)) u
  rw [damp,mul_add,←Real.exp_add] at a
  rw [damp,damp,cost_norm F y w,one_mul,neg_add]
  unfold damp at b
  linarith only [a,b]

theorem pay_mean (b : Geometry) (β : ℝ) {P : Config b.n → ℝ} (y : ∀ U, 0 ≤ P U)
    (p : Continuous P) {F : Config b.n → ℂ} (c : Continuous F) (w : 0 ≤ t) :
    (∫ U, damp t (F U) * weight false β U ∂linkMeasure b.n) ≤
      (∫ U, damp 1 (cost F P t U) * weight false β U ∂linkMeasure b.n) +
      ∫ U, P U * weight false β U ∂linkMeasure b.n := by
  have j (g : Config b.n → ℝ) (q : Continuous g) :
      Integrable (fun U => g U * weight false β U) (linkMeasure b.n) :=
    (q.mul (weight_continuous b false β)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have v (s : ℝ) {f : Config b.n → ℂ} (a : Continuous f) :
      Integrable (fun U => damp s (f U) * weight false β U) (linkMeasure b.n) :=
    j _ (continuous_const.mul a.norm).neg.rexp
  rw [←integral_add (v 1 (cost_continuous t c p)) (j _ p)]
  exact integral_mono (v _ c) ((v 1 (cost_continuous t c p)).add (j _ p)) fun U =>
    (mul_le_mul_of_nonneg_right (damp_cost y F w U) (weight_nonneg _ _ _)).trans_eq (add_mul _ _ _)

end ExactContacts.Fluctuation
