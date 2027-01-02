import ExactContacts.ZeroCost

/-!
# Uniform local bounds for the untruncated logarithm on A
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

def logarithmic (b : Geometry) (β r C : ℝ) (F : Config b.n → ℂ) :=
  (∫ U in {U | F U = 0}, weight false β U ∂linkMeasure b.n) = 0 ∧
  Integrable (fun U => shortfall r 0 (F U) * weight false β U) (linkMeasure b.n) ∧
  (∫ U, shortfall r 0 (F U) * weight false β U ∂linkMeasure b.n) ≤ C * mass false b.n β ∧
  ∀ s : ℝ, s * (∫ U in {U | ‖F U‖ ≤ r / Real.exp s}, weight false β U ∂linkMeasure b.n) ≤
    C * mass false b.n β

theorem visible_log (d m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ b : Geometry, N ≤ b.n →
    ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ r : ℝ, 0 < r →
    ∀ (x : Site b.n) {F : Config b.n → ℂ}, Continuous F → OnCurves d F →
      Supported (region x m) F → Visible (Real.sqrt (β+1)) r F → logarithmic b β r C F := by
  obtain ⟨C,c,M,u⟩ := one_loss d m
  refine ⟨C,c,M,?_⟩
  intro b j β p k r y x F h e t w
  have a := u b j β p k r y x h e t w
  have f := weight_continuous b false β
  have v : ∀ U : Config b.n, 0 ≤ weight false β U := weight_nonneg false β
  have z := (positive b false (zero_le_one.trans p)).le
  obtain ⟨q,l⟩ := limit_loss h f v (mul_nonneg c.le z) a
  exact ⟨zeros_null h f v y a,q,l,loss_tail h f v y a⟩

end ExactContacts.Fluctuation
