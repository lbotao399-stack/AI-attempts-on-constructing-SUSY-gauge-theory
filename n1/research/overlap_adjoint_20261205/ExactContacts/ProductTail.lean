import ExactContacts.ThinProduct

/-!
# Arbitrary volume-exponential suppression of the small-product event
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
variable {r B L q : ℝ}

theorem product_rare (d m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ) [NeZero n], 2*m+1 < n →
    ∀ β : ℝ, 1 ≤ β → β ≤ (n:ℝ)^2 → ∀ r : ℝ, 0 < r →
    ∀ (x : Site n) (F : Site n → Config n → ℂ), localFamily d m β r x F →
    ∀ (P : Bool) (L : ℝ),
    (∫ U in thin P F r L, bare P β U ∂linkMeasure n) ≤
      scale n β * (Real.exp (-(fraction d m * L)) * B)^(n^4) := by
  obtain ⟨B,b,t⟩ := exponential_loss d m
  refine ⟨B,b,?_⟩
  intro n _ z β p k r a x F e P L
  let η := r / Real.exp (((n^4:ℕ):ℝ)*L)
  have v : 0 < η := by unfold η; positivity
  let G := fun U => Real.exp (fraction d m * losses F r η (periodic P U)) * bare P β U
  have j : Integrable G (linkMeasure n) :=
    (((continuous_const.mul ((losses_cont (fun i => (e i).1) r v).comp (periodic_cont P))).rexp).mul
      (bare_continuous P β)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (setIntegral_mono_on (bare_int _ _).integrableOn
    (j.const_mul (Real.exp (-(fraction d m * L))^(n^4))).integrableOn
    (thin_meas P (fun i => (e i).1) r L) ?_).trans ?_
  · intro U h
    unfold G
    rw [←mul_assoc,←Real.exp_nat_mul,←Real.exp_add]
    apply le_mul_of_one_le_left (bare_nonneg _ _ _) (Real.one_le_exp ?_)
    have y := product_loss F a L (periodic P U) h
    change _ ≤ losses F r η (periodic P U) at y
    linarith only [mul_le_mul_of_nonneg_left y (fraction_pos d m).le]
  rw [integral_const_mul,mul_pow]
  exact (mul_le_mul_of_nonneg_left ((setIntegral_le_integral j
    (.of_forall fun U => mul_nonneg (Real.exp_pos _).le (bare_nonneg _ _ _))).trans
      (t n z β p k r a.le x F e P η v)) (by positivity)).trans_eq (by ring)

end ExactContacts.Fluctuation
