import SeaFloor.Wrap
import SeaFloor.Return

/-! On the shortest circle the colour sum retains at least four per axis. The deficit from complete reinforcement is fixed by the fundamental holonomy. -/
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

theorem small_color (U : Config 2) (x : Site 2) (μ i : Fin 4) :
    (∑ a : Fin 3, columnMass (shift U μ - star (shift U μ)) (x,i,a)) =
      4 + 8 * (fundamental (loopTwo U x μ) 0 0).re ^ 2 := by
  simp only [return_formula _ (actual_shift_unitaryL U μ) (actual_shift_unitaryR U μ),
    seam_entry,Complex.neg_re,mul_neg,sub_neg_eq_add,Finset.sum_add_distrib,← Finset.mul_sum]
  have t := adjoint_trace_real (loopTwo U x μ)
  simp only [Matrix.trace,Matrix.diag_apply,Complex.re_sum] at t
  rw [t]
  norm_num
  ring

theorem small_total (U : Config 2) (x : Site 2) (i : Fin 4) :
    16 ≤ ∑ a : Fin 3, columnMass (defect U) (x,i,a) := by
  simp only [column_split (by decide : 2 ≤ 2)]
  rw [Finset.sum_comm]
  calc
    (16:ℝ) = ∑ _μ : Fin 4, (4:ℝ) := by norm_num
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro μ _
      rw [small_color]
      exact le_add_of_nonneg_right (by positivity)

#print axioms XuGap.SeaFloor.small_color
#print axioms XuGap.SeaFloor.small_total

end XuGap.SeaFloor
