import ExactContacts.PackedTest

/-!
# Passing the finite trial estimate through the original vacuum integral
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

theorem transfer_avg (b : Geometry) {ι : Type} [Fintype ι] [Nonempty ι] (W : ι → Config b.n)
    (g : 0 ≤ β) (p : 1 ≤ R) (u : R^2 = β+1)
    (a : ∀ z l, ‖(1:Mat2)-fundamental (W z l)‖ ≤ 4/R)
    {f : Config b.n → ℝ} (c : Continuous f) (v : ∀ U, 0 ≤ f U)
    (m : ∀ U, avg (fun z => f (W z * U)) ≤ C) :
    (∫ U, f U * weight false β U ∂linkMeasure b.n) ≤
      C * ∫ U, envelope β R U ∂linkMeasure b.n := by
  let G := fun z U => f (W z * U) * weight false β (W z * U)
  have h (z) : Continuous (G z) :=
    (c.mul (weight_continuous b false β)).comp (continuous_const.mul continuous_id)
  rw [←avg_const (ι:=ι) (∫ U, f U * weight false β U ∂linkMeasure b.n)]
  have r (z : ι) : (∫ U, G z U ∂linkMeasure b.n) =
      (∫ U, f U * weight false β U ∂linkMeasure b.n) :=
    multiply_haar (W z) (fun U => f U * weight false β U)
  have d := avg_integral G h
  simp only [r] at d
  rw [←d,←integral_const_mul]
  refine integral_mono ((avg_continuous G h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (((envelope_continuous β R).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul C) fun U => ?_
  dsimp only
  rw [mul_comm C]
  apply le_trans _ (mul_le_mul_of_nonneg_left (m U) (envelope_nonneg β R U))
  rw [←avg_constant]
  apply avg_mono
  intro z
  exact (mul_le_mul_of_nonneg_left (weight_envelope b g p u (a z) U)
    (v (W z * U))).trans_eq (mul_comm _ _)

theorem packed_integral (b : Geometry) [NeZero J] {F : Config b.n → ℂ}
    {s : Finset (Link b.n)} {T : Finset (Site b.n)}
    (g : 0 ≤ β) (p : 1 ≤ R) (u : R^2 = β+1) (c : Continuous F)
    (r : Supported s F) (w : Apart s T) (a₀ : SampleBound s F L t R J) :
    (∫ U, packed T F L t U * weight false β U ∂linkMeasure b.n) ≤
      2^T.card * ∫ U, envelope β R U ∂linkMeasure b.n := by
  apply transfer_avg b (ι:=T → Choices b.n J) (multiplier s R) g p u (multiplier_bound s p)
    (packed_continuous c _ _ _) (fun _ => (Real.exp_pos _).le)
  exact fun U => packed_avg r w a₀ U

end ExactContacts.Fluctuation
