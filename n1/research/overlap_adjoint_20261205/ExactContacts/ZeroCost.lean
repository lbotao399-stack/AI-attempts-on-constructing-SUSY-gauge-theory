import ExactContacts.LogLimit

/-!
# Explicit small-value estimate and exact nullity of the zero fibre
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

attribute [local instance] Radial.linkProb
variable {r A : ℝ} {F : Config n → ℂ} {W : Config n → ℝ}

omit [NeZero n] in
theorem loss_tail (a : Continuous F) (w : Continuous W) (y : ∀ U, 0 ≤ W U) (p : 0 < r)
    (h : ∀ η : ℝ, 0 < η →
      (∫ U, shortfall r η (F U) * W U ∂linkMeasure n) ≤ A) (s : ℝ) :
    s * (∫ U in {U | ‖F U‖ ≤ r / Real.exp s}, W U ∂linkMeasure n) ≤ A := by
  have z : 0 < r / Real.exp s := by positivity
  let η := r / Real.exp s
  have i := (((shortfall_cont r z).comp a).mul w).integrable_of_hasCompactSupport
    (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
  have j := w.integrable_of_hasCompactSupport (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
  rw [←integral_const_mul]
  apply le_trans _ (h _ z)
  refine (setIntegral_mono_on (j.const_mul s).integrableOn i.integrableOn
    (measurableSet_le a.norm.measurable measurable_const) ?_).trans
    (setIntegral_le_integral i (.of_forall fun U => mul_nonneg (shortfall_nonneg _ _ _) (y U)))
  intro U b
  apply mul_le_mul_of_nonneg_right _ (y U)
  change ‖F U‖ ≤ η at b
  have e : r / η = Real.exp s := by unfold η;field_simp
  change s ≤ shortfall r η (F U)
  rw [shortfall,max_eq_left b,e]
  exact (Real.log_exp s).symm.trans_le (Real.log_le_log (Real.exp_pos _) (le_max_right _ _))

omit [NeZero n] in
theorem zeros_null (a : Continuous F) (w : Continuous W) (y : ∀ U, 0 ≤ W U) (p : 0 < r)
    (h : ∀ η : ℝ, 0 < η →
      (∫ U, shortfall r η (F U) * W U ∂linkMeasure n) ≤ A) :
    (∫ U in {U | F U = 0}, W U ∂linkMeasure n) = 0 := by
  apply le_antisymm _ (integral_nonneg y)
  by_contra! t
  let v := ∫ U in {U | F U = 0}, W U ∂linkMeasure n
  let s := max 1 (A/v + 1)
  have j := w.integrable_of_hasCompactSupport (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
  have u : 0 ≤ s := zero_le_one.trans (le_max_left _ _)
  have e : s * v ≤ A := by
    refine le_trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set j.integrableOn
      (.of_forall y) ?_) u) (loss_tail a w y p h s)
    exact Eventually.of_forall fun U b => by
      change F U = 0 at b
      change ‖F U‖ ≤ r / Real.exp s
      rw [b,norm_zero]
      positivity
  have q : A/v < s := (lt_add_one _).trans_le (le_max_right _ _)
  exact (not_lt_of_ge e) ((div_lt_iff₀ t).mp q)

end ExactContacts.Fluctuation
