import ExactContacts.FluxTrial
import ExactContacts.PackingTrial

/-!
# Transferring an arbitrary packed test onto the original Haar integral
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
variable {C : ℝ}

theorem transfer_bare (P : Bool) {ι : Type} [Fintype ι] [Nonempty ι] (W : ι → Config n)
    (g : 0 ≤ β) (p : 1 ≤ R) (u : R^2 = β+1)
    (a : ∀ z l, ‖(1:Mat2)-fundamental (W z l)‖ ≤ 4/R)
    {f : Config n → ℝ} (c : Continuous f) (v : ∀ U, 0 ≤ f U)
    (m : ∀ U, avg (fun z => f (W z * U)) ≤ C) :
    (∫ U, f (periodic P U) * bare P β U ∂linkMeasure n) ≤
      C * ∫ U, envelope β R U ∂linkMeasure n := by
  let G := fun z U => f (periodic P (W z * U)) * bare P β (W z * U)
  have h (z) : Continuous (G z) :=
    ((c.comp (periodic_cont P)).mul (bare_continuous P β)).comp (continuous_const.mul continuous_id)
  rw [←avg_const (ι:=ι) (∫ U, f (periodic P U) * bare P β U ∂linkMeasure n)]
  have r (z : ι) : (∫ U, G z U ∂linkMeasure n) =
      (∫ U, f (periodic P U) * bare P β U ∂linkMeasure n) :=
    multiply_haar (W z) (fun U => f (periodic P U) * bare P β U)
  have d := avg_integral G h
  simp only [r] at d
  rw [←d,←periodic_haar P (envelope (n:=n) β R),←integral_const_mul]
  refine integral_mono ((avg_continuous G h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((((envelope_continuous β R).comp
      (periodic_cont P)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul C)
        fun U => ?_
  dsimp only [Function.comp_apply]
  rw [mul_comm C]
  apply le_trans _ (mul_le_mul_of_nonneg_left (m (periodic P U)) (envelope_nonneg β R _))
  rw [←avg_constant]
  apply avg_mono
  intro z
  refine (mul_le_mul_of_nonneg_left (common_envelope P g p u (a z) U)
    (v (periodic P (W z * U)))).trans_eq ?_
  rw [periodic_left,mul_comm]

end ExactContacts.Fluctuation
