import ExactContacts.LocalSmall

/-!
# A norm comparison on the actual gauge law for finite link polynomials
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

theorem local_mean (d K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Geometry, ∀ β : ℝ, 0 ≤ β → β ≤ (b.n:ℝ)^2 →
      ∀ {F : Config b.n → ℂ} {s : Finset (Link b.n)}, s.card ≤ K →
      Continuous F → OnCurves d F → Supported s F → ∀ A,
      ‖F A‖ * mass false b.n β ≤ C*(β+1)^(4*d*K) *
        ∫ U, ‖F U‖ * weight false β U ∂linkMeasure b.n := by
  obtain ⟨C,u,r⟩ := small_values d K (by norm_num : (0:ℝ) < 1/2)
  refine ⟨2*C,by positivity,?_⟩
  intro b β g z F s k c e h A
  have o (U) := mul_nonneg (norm_nonneg (F U)) (weight_nonneg false β U)
  have v : 0 ≤ ∫ U, ‖F U‖ * weight false β U ∂linkMeasure b.n := integral_nonneg o
  by_cases a : F A = 0
  · rw [a,norm_zero,zero_mul]; positivity
  let S := {U | C*(β+1)^(4*d*K)*‖F U‖ ≤ ‖F A‖}
  have m : MeasurableSet S :=
    measurableSet_le (measurable_const.mul c.norm.measurable) measurable_const
  have t := r b β g z k c e h A a
  have l := integral_add_compl m (weight_int b false β)
  rw [weight_mass b] at l
  have y : mass false b.n β ≤ 2 * (∫ U in Sᶜ, weight false β U ∂linkMeasure b.n) := by
    linarith only [l,t]
  have i := (c.norm.mul (weight_continuous b false β)).integrable_of_hasCompactSupport
    (μ:=linkMeasure b.n) (HasCompactSupport.of_compactSpace _)
  refine (mul_le_mul_of_nonneg_left y (norm_nonneg _)).trans ?_
  rw [mul_left_comm,mul_assoc 2 C,mul_assoc 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_le_integral (s:=Sᶜ) i
    (.of_forall o)) (by positivity))
  rw [←integral_const_mul,←integral_const_mul]
  apply setIntegral_mono_on ((weight_int b false β).const_mul _).integrableOn
    (i.const_mul _).integrableOn m.compl
  intro U j
  have p : ‖F A‖ < C*(β+1)^(4*d*K)*‖F U‖ := not_le.mp j
  exact (mul_le_mul_of_nonneg_right p.le (weight_nonneg _ _ _)).trans_eq (mul_assoc _ _ _)

end ExactContacts.Fluctuation
