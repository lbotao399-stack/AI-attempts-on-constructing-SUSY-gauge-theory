import ExactContacts.FluxAngle
import ExactContacts.PackingIntegral

/-!
# The same rotation envelope for periodic links and the original twisted links
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature Radial
attribute [local instance] linkProb

theorem common_envelope (P : Bool) (g : 0 ≤ β) (p : 1 ≤ R) (u : R^2 = β+1)
    {W : Config n} (a : ∀ l, ‖(1:Mat2)-fundamental (W l)‖ ≤ 4/R) (U : Config n) :
    bare P β (W*U) ≤ envelope β R (periodic P U) := by
  have b : bare P β (W*U) ≤
      (Real.exp β * Real.exp 2)^(6*n^4) * timeProduct (strips n) R (periodic P (W*U)) := by
    cases P
    · exact ap_majorant g u _
    exact magnetic_majorant g u _
  refine b.trans ?_
  rw [periodic_left,envelope,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [timeProduct]
  refine (Finset.prod_le_prod (fun _ _ => (gaussian_pos _ _).le)
    (fun l _ => gaussian_change a p _ l)).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,strip_count,←pow_mul]
  apply mul_le_mul_of_nonneg_right _ (timeProduct_positive _ _ _).le
  refine pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) ?_
  calc
    _ ≤ 3*n*n^3 := by gcongr; omega
    _ = _ := by ring

omit [NeZero n] in
theorem periodic_haar (P : Bool) (f : Config n → ℝ) :
    (∫ U, f (periodic P U) ∂linkMeasure n) = ∫ U, f U ∂linkMeasure n := by
  cases P
  · rfl
  have h := (shift_preserving n).integral_comp' f
  simp only [shift_eq] at h
  exact h

end ExactContacts.Fluctuation
