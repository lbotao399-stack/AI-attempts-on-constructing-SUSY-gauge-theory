import Regularity.WeightedTerms

/-!
# A single power absorbs the potential and the outer error
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


variable {a x : Vec} {z C L K ε : ℝ} {N : ℕ} {u : Vec → Fiber}

theorem gain_budget (p : 0 < z) (m : z ≤ 1) (s : 4*K + 2*C ≤ (N:ℝ)/4096)
    (a x : Vec) (v : Trial) :
    (4*K+2*C)*radSq a x*weightedMass a z N v x ≤ gainTerm a z N v x := by
  by_cases h : maskFn a z x = 0
  · simp only [gainTerm,weightedMass,cut_eval,h,zero_smul,smul_zero,norm_zero,
      zero_pow (by decide : 2 ≠ 0),mul_zero,le_refl]
  have b : z ≤ radSq a x := le_of_not_gt fun t => h (window_start p t.le)
  have d : radSq a x ≤ 32 := le_of_not_gt fun t => h (window_end z t.le)
  rw [gainTerm,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    (4*K+2*C)*radSq a x ≤ (N:ℝ)/4096*radSq a x :=
      mul_le_mul_of_nonneg_right s (rad_nonneg _ _)
    _ = (N:ℝ)*((1/4096)*radSq a x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_gain p m b d) (Nat.cast_nonneg _)

#print axioms XuGap.MagneticGrid.Regularity.gain_budget

end XuGap.MagneticGrid.Regularity
