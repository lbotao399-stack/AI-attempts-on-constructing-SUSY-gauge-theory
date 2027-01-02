import ExactContacts.ContactSmall

/-!
# An integrated lower bound uniform even in the coefficients and the subtraction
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

theorem exclude (b : Geometry) (β : ℝ) {F : Config b.n → ℂ} (c : Continuous F)
    {D A : ℝ} (v : 0 ≤ D) (p : 0 ≤ A)
    (s : (∫ U in {U | D * ‖F U‖ ≤ A}, weight false β U ∂linkMeasure b.n) ≤
      1/2 * mass false b.n β) :
    A * mass false b.n β ≤ 2*D * ∫ U, ‖F U‖ * weight false β U ∂linkMeasure b.n := by
  let S := {U | D * ‖F U‖ ≤ A}
  have q : MeasurableSet S :=
    measurableSet_le (measurable_const.mul c.norm.measurable) measurable_const
  have h := integral_add_compl q (weight_int b false β)
  rw [weight_mass] at h
  have l : mass false b.n β ≤ 2 * ∫ U in Sᶜ, weight false β U ∂linkMeasure b.n := by
    change (∫ U in S, _ ∂_) ≤ _ at s
    linarith only [h,s]
  have e := (c.norm.mul (weight_continuous b false β)).integrable_of_hasCompactSupport
    (μ:=linkMeasure b.n) (HasCompactSupport.of_compactSpace _)
  have t := (setIntegral_mono_on ((weight_int b false β).const_mul A).integrableOn
    (e.const_mul D).integrableOn q.compl fun U i => by
      rw [←mul_assoc D]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge i) (weight_nonneg _ _ _)).trans
    (setIntegral_le_integral (e.const_mul D) (.of_forall fun U =>
      mul_nonneg v (mul_nonneg (norm_nonneg _) (weight_nonneg _ _ _))))
  rw [integral_const_mul,integral_const_mul] at t
  linarith only [t,mul_le_mul_of_nonneg_left l p]

theorem contact_lower (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ b : Geometry, N ≤ b.n →
      ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 →
      ∀ a : ℝ, 0 < a → ∀ (x : Site b.n) (P : Raw), P ∈ rawDim d → ∀ z : ℂ,
      a ^ (-7 : ℝ) * mass false b.n β ≤
        C * (β+1) * ∫ U, ‖defect a x P z U‖ * weight false β U ∂linkMeasure b.n := by
  obtain ⟨C,c,N,t⟩ := contact_small d (by norm_num : (0:ℝ) < 1/2)
  refine ⟨2*C,by positivity,max 4 N,?_⟩
  intro b i β g k a ha x P q z
  rw [mul_assoc 2 C]
  exact exclude b β (defect_continuous (by omega) ha x P z) (by positivity) (by positivity)
    (t b (by omega) β g k a ha x P q z)

end ExactContacts.Fluctuation
