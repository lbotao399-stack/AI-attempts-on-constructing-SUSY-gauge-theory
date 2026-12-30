import XuGap.WardResolventNative
import XuGap.WardResolventCenter

/-!
# The normalized physical response criterion

The exponential sees only low deviations of the measured trace.
Its center is the actual mean under the same positive law.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.Measured.Sea (total)
open XuGap.WardGram
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m t : ℝ)

def baseline (n : ℕ) [NeZero n] :=
  response (slotCount n) t (center β m 1 t n)

def scalar (n : ℕ) [NeZero n] :=
  total n β (testMass m t) * Real.exp (-baseline β m t n)

def deficit (n : ℕ) [NeZero n] :=
  ∫ U, Real.exp ((1+t^2) * (center β m 1 t n - reading m 1 t U)) ∂shifted β m t n

theorem scalar_pos (e : Even n) (ht : 0 < t) : 0 < scalar β m t n :=
  mul_pos (Measured.Sea.total_pos _ _ e (testMass_pos m ht)) (Real.exp_pos _)

theorem deficit_nn : 0 ≤ deficit β m t n :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem split_natural (e : Even n) (ht : 0 < t) :
    nativeIntegral β m t n = scalar β m t n * deficit β m t n := by
  have hp := (Measured.Sea.total_pos β _ e (testMass_pos m ht)).ne'
  have h := sea_marginal β _ e (testMass_pos m ht) (fun U => Real.exp (-force m t U))
  have hv : nativeIntegral β m t n = total n β (testMass m t) *
      ∫ U, Real.exp (-force m t U) ∂shifted β m t n := by
    rw [shifted,h,mul_div_cancel₀ _ hp]
    rfl
  rw [hv,scalar,mul_assoc,deficit]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  dsimp only
  rw [← Real.exp_add,force,baseline,response,response]
  congr 1
  ring

theorem physical_test (e : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : 0 < t) :
    comparison β m 2 (bottom 1 t) n ≤
        cost (slotCount n) t * (scalar β m t n * deficit β m t n) ∧
      scalar β m t n * deficit β m t n ≤ comparison β m 2 (top t) n := by
  rw [← split_natural β m t e ht]
  exact natural_bounds β m t e hm hm' ht

#print axioms XuGap.WardResolvent.baseline
#print axioms XuGap.WardResolvent.scalar
#print axioms XuGap.WardResolvent.deficit
#print axioms XuGap.WardResolvent.scalar_pos
#print axioms XuGap.WardResolvent.deficit_nn
#print axioms XuGap.WardResolvent.split_natural
#print axioms XuGap.WardResolvent.physical_test

end XuGap.WardResolvent
