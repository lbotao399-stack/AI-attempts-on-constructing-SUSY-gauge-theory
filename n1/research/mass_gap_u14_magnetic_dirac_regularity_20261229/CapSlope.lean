import Regularity.PeriodicCap

/-!
# The mesh resolution needed for a translating and shrinking pair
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


open Real
variable {δ : ℝ} {a x y : Vec}

theorem chordSum_change (a x y : Vec) : |chordSum a x - chordSum a y| ≤ 32*dist x y := by
  rw [chordSum,chordSum,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, 8*dist x y := by
      apply sum_le_sum
      intro i _
      refine (chord_change _ _).trans ?_
      rw [sub_sub_sub_cancel_right,←Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (by norm_num)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];push_cast;ring

theorem cap_change : ∃ D : ℝ, 0 < D ∧ ∀ (a x y : Vec) (δ : ℝ), 0 < δ →
    |cap a δ x-cap a δ y| ≤ (D/δ^2)*dist x y := by
  obtain ⟨L,p,b⟩ := ramp_change
  refine ⟨32*(L+1),by positivity,fun a x y δ d => ?_⟩
  rw [cap,cap,sub_sub_sub_cancel_left,abs_sub_comm]
  refine (b _ _).trans ?_
  rw [←sub_div,abs_div,abs_of_pos (by positivity : 0 < δ^2)]
  calc
    _ ≤ (L+1)*((32*dist x y)/δ^2) := mul_le_mul (by linarith)
      (div_le_div_of_nonneg_right (chordSum_change a x y) (sq_nonneg _)) (by positivity)
      (by positivity)
    _ = _ := by ring

#print axioms XuGap.MagneticGrid.Regularity.chordSum_change
#print axioms XuGap.MagneticGrid.Regularity.cap_change

end XuGap.MagneticGrid.Regularity
