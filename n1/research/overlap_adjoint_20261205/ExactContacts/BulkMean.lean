import ExactContacts.BulkLog
import ExactContacts.VacuumFloor
import ExactContacts.TiltedReads

/-!
# An extensive logarithmic bound under the original interacting A vacuum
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

theorem bulk_mean (d m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ b : Geometry, N ≤ b.n →
    ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ r : ℝ, 0 ≤ r →
    ∀ (x : Site b.n) (F : Site b.n → Config b.n → ℂ), localFamily d m β r x F →
    ∀ η : ℝ, 0 < η →
    (∫ U, losses F r η U * weight false β U ∂linkMeasure b.n) ≤
      C * (b.n:ℝ)^4 * mass false b.n β := by
  obtain ⟨B,s,l⟩ := exponential_loss d m
  obtain ⟨c,h,M,u⟩ := vacuum_floor
  have w := fraction_pos d m
  refine ⟨B/c/fraction d m,by positivity,max M (2*m+2),?_⟩
  intro b j β p k r y x F q η t
  have i := zero_le_one.trans p
  have v := losses_cont (fun i => (q i).1) r t
  have a : Continuous (fun U => fraction d m * losses F r η U) := continuous_const.mul v
  have e := l b.n (by omega) β p k r y x F q false η t
  let G := fun U => Real.exp (fraction d m * losses F r η U)
  have f : (∫ U, G U * weight false β U ∂linkMeasure b.n) ≤ scale b.n β * B^(b.n^4) := by
    refine le_trans ?_ e
    apply integral_mono_of_nonneg (.of_forall (fun U => mul_nonneg
      (Real.exp_pos _).le (weight_nonneg _ _ _)))
    · exact (a.rexp.mul (bare_continuous _ _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact .of_forall fun U => mul_le_mul_of_nonneg_left (weight_bare b.even false _ U)
      (Real.exp_pos _).le
  have e₁ : B ≤ Real.exp (B/c) * c := (div_le_iff₀ h).mp
    (by linarith only [Real.add_one_le_exp (B/c)])
  have e₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans s) e₁ (b.n^4))
    (scale_pos b.n i).le)
  rw [mul_pow,←Real.exp_nat_mul,mul_left_comm,Nat.cast_pow] at e₂
  have z := exponential_mean b β _ a (f.trans (e₂.trans
    (mul_le_mul_of_nonneg_left (u b (by omega) β i k false) (Real.exp_pos _).le)))
  simp only [mul_assoc (fraction d m)] at z
  rw [integral_const_mul] at z
  apply le_of_mul_le_mul_left _ w
  refine z.trans_eq ?_
  field_simp
  ring

end ExactContacts.Fluctuation
