import ExactContacts.BulkMean
import ExactContacts.SiteLaw

/-!
# The uniform one-site logarithmic moment with no loss in volume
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

theorem read_losses (b : Geometry) (β r : ℝ) {η : ℝ} (p : 0 < η)
    {F : Config b.n → ℂ} (w : Continuous F) :
    (∫ U, losses (fun _ => F) r η U * weight false β U ∂linkMeasure b.n) =
      (b.n:ℝ)^4 * ∫ U, shortfall r η (F U) * weight false β U ∂linkMeasure b.n := by
  have e (z : Site b.n) := absolute_move b (shift z) β (fun U => shortfall r η (F U))
  simp_rw [losses,Finset.sum_mul]
  rw [integral_finset_sum]
  · simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card (Site b.n) = b.n^4
      by simp [Site]; ring,Nat.cast_pow]
  intro z _
  have h : Continuous (shift z).cfg := continuous_pi fun _ => continuous_apply _
  exact (((shortfall_cont r p).comp (w.comp h)).mul
    (weight_continuous b false β)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem one_loss (d m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ b : Geometry, N ≤ b.n →
    ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ r : ℝ, 0 < r →
    ∀ (x : Site b.n) {F : Config b.n → ℂ}, Continuous F → OnCurves d F →
      Supported (region x m) F → Visible (Real.sqrt (β+1)) r F →
    ∀ η : ℝ, 0 < η →
    (∫ U, shortfall r η (F U) * weight false β U ∂linkMeasure b.n) ≤ C * mass false b.n β := by
  obtain ⟨C,c,M,h⟩ := bulk_mean d m
  refine ⟨C,c,M,?_⟩
  intro b j β p k r y x F f u e g η t
  have a := h b j β p k r y.le x (fun _ => F) (fun _ => ⟨f,u,e,g⟩) η t
  rw [read_losses b _ _ t f,mul_comm C,mul_assoc] at a
  exact le_of_mul_le_mul_left a (pow_pos (by exact_mod_cast NeZero.pos b.n) 4)

end ExactContacts.Fluctuation
