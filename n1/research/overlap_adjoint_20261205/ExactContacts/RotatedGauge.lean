import ExactContacts.StripRotation
import ExactContacts.VacuumTilt

/-!
# Integrating the common Gaussian envelope before division by the physical vacuum
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Radial
attribute [local instance] linkProb

def envelope (β R : ℝ) (U : Config n) :=
  (Real.exp 128 ^ 3)^(n^4) * ((Real.exp β * Real.exp 2)^(6*n^4) *
    timeProduct (strips n) (R/2) U)

theorem envelope_continuous (β R : ℝ) : Continuous (envelope (n:=n) β R) :=
  continuous_const.mul (continuous_const.mul (timeProduct_continuous _ _))

theorem envelope_nonneg (β R : ℝ) (U : Config n) : 0 ≤ envelope β R U := by
  have := timeProduct_positive (strips n) (R/2) U
  unfold envelope
  positivity

theorem weight_envelope (b : Geometry) (g : 0 ≤ β) (p : 1 ≤ R) (u : R^2 = β+1)
    {W : Config b.n} (a : ∀ l, ‖(1:Mat2)-fundamental (W l)‖ ≤ 4/R) (U : Config b.n) :
    Curvature.weight false β (W*U) ≤ envelope β R U := by
  refine (Curvature.weight_bare b.even false β _).trans ((ap_majorant g u _).trans ?_)
  rw [envelope,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [timeProduct]
  refine (Finset.prod_le_prod (fun _ _ => (gaussian_pos _ _).le)
    (fun l _ => gaussian_change a p U l)).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,strip_count,←pow_mul]
  apply mul_le_mul_of_nonneg_right _ (timeProduct_positive _ _ _).le
  refine pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) ?_
  calc
    _ ≤ 3*b.n*b.n^3 := by gcongr; omega
    _ = _ := by ring

def overhead := Real.exp 128 ^ 3 * (gaugeCost 2 * (2:ℝ)^12)

theorem overhead_pos : 1 ≤ overhead := by
  unfold overhead gaugeCost
  repeat' first | apply one_le_mul_of_one_le_of_one_le | apply one_le_pow₀
  all_goals norm_num [Real.one_le_exp_iff]

theorem envelope_mass (g : 0 ≤ β) (k : β ≤ (n:ℝ)^2) :
    (∫ U, envelope β (Real.sqrt (β+1)) U ∂linkMeasure n) ≤
      Curvature.scale n β * overhead^(n^4) := by
  let R := Real.sqrt (β+1)
  have q : 0 < R := by unfold R; positivity
  have h := gauge_cost (by norm_num : (1:ℝ) ≤ 2) (by positivity : 0 < R/2)
    ((show R/2 ≤ R by linarith).trans (fitted_scale n k)) β
  have t : 0 < n^4 := pow_pos (NeZero.pos _) _
  have j := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 9*n^4+3 ≤ 12*n^4 by omega)
  rw [show (R/2)⁻¹ = 2*R⁻¹ by rw [inv_div,div_eq_mul_inv],mul_pow (2:ℝ)] at h
  unfold envelope
  rw [integral_const_mul,integral_const_mul,time_average _ (Finset.Subset.refl _),strip_count]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  unfold overhead Curvature.scale
  rw [mul_pow (Real.exp 128 ^ 3),mul_pow (gaugeCost 2),←pow_mul (2:ℝ)]
  have a := gaugeCost_pos (by norm_num : (1:ℝ) ≤ 2)
  refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ R⁻¹^(9*n^4+3)))
        (by positivity : 0 ≤ Real.exp β^(6*n^4)*gaugeCost 2^(n^4)))
      (by positivity : 0 ≤ (Real.exp 128 ^ 3)^(n^4))).trans_eq ?_
  dsimp [R]
  ring

end ExactContacts.Fluctuation
