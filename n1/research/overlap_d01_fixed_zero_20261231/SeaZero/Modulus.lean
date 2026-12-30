import SeaZero.Coordinate

/-! A joint error budget independent of the Borel test, including tests chosen separately at each mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
variable {r : FixedRegulator} {f w : Family (bare r)} {q : Spectator (bare r)} {A B M : ℝ}
  (hf : Controlled (stage r 0) f A) (hw : Controlled (stage r 0) w B)
  (hq : Measurable q) (bq : ∀ x, ‖q x‖ ≤ M)

def modulus (r : FixedRegulator) (f w : Family (bare r)) (M m : ℝ) :=
  ∑ i : Fin (depth r + 1), ‖slope r i m‖ * (M * readTV (stage r i.val) f w)

theorem modulus_cont :
    ContinuousAt (modulus r f w M) 0 := by
  unfold modulus
  rw [ContinuousAt]
  exact tendsto_finset_sum _ (fun i _ => (slope_at r i).tendsto.norm.mul tendsto_const_nhds)

include hf hw hq bq

theorem score_difference {m : ℝ} (hm : volume r m ≠ 0) :
    score r f w q m - value (bare r) f w q =
    (m:ℂ) * ∑ i : Fin (depth r+1), slope r i m * value (stage r i.val) f w q := by
  rw [← score_bare,score_coordinates hf hw hq bq,score_coordinates hf hw hq bq,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul,coordinate_sub r i hm, mul_assoc]

theorem uniform_test {m : ℝ} (hm : volume r m ≠ 0) :
    ‖score r f w q m - value (bare r) f w q‖ ≤ |m| * modulus r f w M m := by
  rw [score_difference hf hw hq bq hm,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (grid_bound hf hw bq i.val) (norm_nonneg _)

#print axioms XuGap.SeaZero.modulus
#print axioms XuGap.SeaZero.modulus_cont
#print axioms XuGap.SeaZero.score_difference
#print axioms XuGap.SeaZero.uniform_test

end XuGap.SeaZero
