import SeaFloor.SmallCircle

/-! A uniform bound in both geometries and the stronger separated-orientation constant. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

def gain (d : ℕ) : ℝ := if 3 ≤ d then 2 / 199 else 4 / 597

theorem gain_pos (d : ℕ) : 0 < gain d := by unfold gain; split <;> norm_num

theorem color_floor (hn : 2 ≤ n) (U : Config n) (x : Site n) (i : Fin 4) :
    (∑ _ : Fin 3, (796 * gain n)) ≤ ∑ a : Fin 3, columnMass (defect U) (x,i,a) := by
  by_cases hn' : 3 ≤ n
  · norm_num [gain,hn',column_eight hn']
  have e : n = 2 := by omega
  subst n
  convert small_total U x i using 1
  norm_num [gain]

theorem defect_floor (hn : 2 ≤ n) (U : Config n) :
    (Fintype.card (Slot n) : ℝ) * (796 * gain n) ≤ square (defect U) := by
  change _ ≤ ∑ j, columnMass (defect U) j
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro x _
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum (fun i _ => color_floor hn U x i)

include h in
theorem center_floor (hn : 2 ≤ n) :
    (Fintype.card (Slot n) : ℝ) * gain n ≤ square (center U m) := by
  linarith only [defect_floor hn U,defect_bound h]

#print axioms XuGap.SeaFloor.gain
#print axioms XuGap.SeaFloor.gain_pos
#print axioms XuGap.SeaFloor.color_floor
#print axioms XuGap.SeaFloor.defect_floor
#print axioms XuGap.SeaFloor.center_floor

end XuGap.SeaFloor
