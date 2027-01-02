import ExactContacts.LocalTest

/-!
# The uniform small-value bound, relative to one arbitrary nonzero evaluation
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
variable {ε : ℝ}

theorem small_values (d K : ℕ) (p : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Geometry, ∀ β : ℝ, 0 ≤ β → β ≤ (b.n:ℝ)^2 →
      ∀ {F : Config b.n → ℂ} {s : Finset (Link b.n)}, s.card ≤ K →
      Continuous F → OnCurves d F → Supported s F → ∀ A, F A ≠ 0 →
      (∫ U in {U | C*(β+1)^(4*d*K)*‖F U‖ ≤ ‖F A‖},
        weight false β U ∂linkMeasure b.n) ≤ ε * mass false b.n β := by
  obtain ⟨C,u,r⟩ := local_test d K (div_pos p (Real.exp_pos 1))
  refine ⟨C,u,?_⟩
  intro b β g z F s k c e h A a
  let t := C*(β+1)^(4*d*K)/‖F A‖
  have y := norm_pos_iff.mpr a
  let S := {U | C*(β+1)^(4*d*K)*‖F U‖ ≤ ‖F A‖}
  have m : MeasurableSet S :=
    measurableSet_le (measurable_const.mul c.norm.measurable) measurable_const
  have i : Integrable (fun U => damp t (F U) * weight false β U) (linkMeasure b.n) :=
    ((show Continuous (fun U => damp t (F U)) from (continuous_const.mul c.norm).neg.rexp).mul
      (weight_continuous b false β)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (setIntegral_mono_on (weight_int b false β).integrableOn
    (i.const_mul (Real.exp 1)).integrableOn m ?_).trans ?_
  · intro U w
    change _ ≤ Real.exp 1 * (damp t (F U) * weight false β U)
    rw [←mul_assoc,damp,←Real.exp_add]
    apply le_mul_of_one_le_left (weight_nonneg _ _ _) (Real.one_le_exp ?_)
    have v : t*‖F U‖ ≤ 1 := by
      unfold t
      rw [div_mul_eq_mul_div,div_le_one y]
      exact w
    linarith
  rw [integral_const_mul]
  have v := (setIntegral_le_integral (s:=S) i
    (.of_forall (fun U => mul_nonneg (damp_nonneg _ _) (weight_nonneg _ _ _)))).trans
      (r b β g z k c e h A a)
  apply (mul_le_mul_of_nonneg_left v (Real.exp_pos 1).le).trans_eq
  rw [← mul_assoc,mul_div_cancel₀ _ (Real.exp_pos _).ne']

end ExactContacts.Fluctuation
