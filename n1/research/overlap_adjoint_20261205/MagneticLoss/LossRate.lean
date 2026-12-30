import LossWeight

/-!
# Single-column tests give a lower bound on the exact available integral
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure; infer_instance
variable [NeZero n] [NeZero m]
variable {d : Draw n m} {D : Layer n m} {x : Density n} {r ρ : ℝ}
    {F G : Set (Site n)} {H J : Set (Site m)}
variable (h : ∀ U, spinRows (D.S U)) (z : ∀ U, rowEstimate (D.S U) ρ r)
    (u₀ : coversRegion F H ρ) (v₀ : coversRegion G J ρ) (p : ∀ U, pairCone (x.v U))
abbrev trial (d : Draw n m) :=
  Config n → d.P.label → Config m → Matrix (Slot m) (Slot n) ℂ

def Draw.testIntegral (d : Draw n m) (D : Layer n m) (x : Density n)
    (H J : Set (Site m)) (T B : trial d) :=
  ∫⁻ V, ∫⁻ U, ∑ t, ENNReal.ofReal (d.mass t U V *
    (linearChange (D.S (d.input t (U,V))) (T U t V) H J (x.v U) +
     linearChange (D.S (d.input t (U,V))) (B U t V) J H (x.v U))) ∂linkMeasure n ∂linkMeasure m

omit [NeZero n] [NeZero m] in
include z u₀ v₀ p in
theorem Draw.test_le {T B : trial d} {e : ℝ}
    (tu : coversRegion F H e) (tv : coversRegion G J e)
    (l : ∀ U t V, rowEstimate (T U t V) e r)
    (w : ∀ U t V, rowEstimate (B U t V) e r) :
    d.testIntegral D x H J T B ≤ d.singleIntegral D x r F G H J := by
  refine lintegral_mono fun V => lintegral_mono fun U => ?_
  rw [singles,ENNReal.ofReal_sum_of_nonneg]
  · refine sum_le_sum fun t _ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add (linearChange.le (z _) (l U t V) tu (p U) J)
        (linearChange.le (z _) (w U t V) tv (p U) H)) (d.mass_pos _ _ _))
  exact fun t _ => mul_nonneg (d.mass_pos _ _ _) (add_nonneg
    (oneLoss.nonneg (z _) u₀ (p U) J) (oneLoss.nonneg (z _) v₀ (p U) H))

def Draw.covers (d : Draw n m) (D : Layer n m) (x : Density n) (r : ℝ)
    (F G : Set (Site n)) (H J : Set (Site m)) (t : ℝ) :=
  t * areaMass (d.forward D x) H J ≤ (d.singleIntegral D x r F G H J).toReal

include h z u₀ v₀ p in
theorem Draw.covers_of_test {T B : trial d} {e t : ℝ}
    (tu : coversRegion F H e) (tv : coversRegion G J e)
    (l : ∀ U j V, rowEstimate (T U j V) e r)
    (w : ∀ U j V, rowEstimate (B U j V) e r)
    (a : t * areaMass (d.forward D x) H J ≤ (d.testIntegral D x H J T B).toReal) :
    d.covers D x r F G H J t :=
  a.trans (ENNReal.toReal_mono (d.singleIntegral_finite h z u₀ v₀ p)
    (d.test_le z u₀ v₀ p tu tv l w))

theorem Draw.covers_zero (d : Draw n m) (D : Layer n m) (x : Density n) (r : ℝ)
    (F G : Set (Site n)) (H J : Set (Site m)) : d.covers D x r F G H J 0 := by
  unfold covers
  rw [zero_mul]
  exact ENNReal.toReal_nonneg

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Draw.test_le
#print axioms XuGap.MagneticGrid.Centered.Draw.covers_of_test
#print axioms XuGap.MagneticGrid.Centered.Draw.covers_zero

/-!
# Converting the positive measured loss into the signed step calibration
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure; infer_instance
variable [NeZero n] [NeZero m]
variable {d : Draw n m} {D : Layer n m} {x : Density n} {r ρ : ℝ}
    {F G : Set (Site n)} {H J : Set (Site m)}
variable (h : ∀ U, spinRows (D.S U)) (z : ∀ U, rowEstimate (D.S U) ρ r)
    (u₀ : coversRegion F H ρ) (v₀ : coversRegion G J ρ) (p : ∀ U, pairCone (x.v U))
def afterLoss (r t : ℝ) := r * Real.exp (-Real.log (1+t)/2)

theorem save_log {t : ℝ} (p : 0 ≤ t) : t - t^2 ≤ Real.log (1+t) := by
  have h : 0 < 1+t := by positivity
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos h)
  rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ h]
  nlinarith [show 0 ≤ t^3 by positivity]

theorem save_step {X Y R t r : ℝ} (p : 0 ≤ t) (a : Y + R ≤ r^2 * X)
    (b : t * Y ≤ R) : Y ≤ afterLoss r t ^ 2 * X := by
  have h : 0 < 1+t := by positivity
  have u : Real.exp (Real.log (1+t)) * Y ≤ r^2 * X := by
    rw [Real.exp_log h,add_mul,one_mul]
    exact (add_le_add le_rfl b).trans a
  have g := mul_le_mul_of_nonneg_left u (Real.exp_pos (-Real.log (1+t))).le
  rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at g
  rw [afterLoss,mul_pow,sq (Real.exp _),←Real.exp_add,add_halves,mul_comm (r^2),mul_assoc]
  exact g

include h z u₀ v₀ p in
theorem Draw.improve {t : ℝ} (b : 0 ≤ t) (w : d.covers D x r F G H J t) :
    areaMass (d.forward D x) H J ≤ afterLoss r t ^ 2 * areaMass x F G :=
  save_step b
    (d.area_loss h z u₀ v₀ p) w

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.save_log
#print axioms XuGap.MagneticGrid.Centered.save_step
#print axioms XuGap.MagneticGrid.Centered.Draw.improve
