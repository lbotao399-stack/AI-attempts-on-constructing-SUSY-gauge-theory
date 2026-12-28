import BareBorel

/-!
# Continuity before summing the Wilson series
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)

theorem continuous_link : Continuous fundamental :=
  continuous_subtype_val.comp continuous_subtype_val

theorem continuous_seam (n : ℕ) : Continuous (seam (n:=n)) := by
  apply continuous_pi
  intro i
  exact (continuous_apply i).mul continuous_const

theorem continuous_color (i j : Fin 3) : Continuous (fun u : SU2 => adjColor u i j) := by
  apply continuous_const.mul
  exact Complex.continuous_re.comp (((continuous_const.matrix_mul continuous_link).matrix_mul
    continuous_const).matrix_mul continuous_link.matrix_conjTranspose).matrix_trace

variable [NeZero n]

theorem continuous_shift (w : Site n → Fin 4 → ℝ) (μ : Fin 4) :
    Continuous (fun U : Config n => fineShift U w μ) := by
  apply continuous_matrix
  intro i j
  unfold fineShift
  split
  · exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_color _ _).comp (continuous_apply _)))
  · exact continuous_const

theorem continuous_kernel (w : Site n → Fin 4 → ℝ) :
    Continuous (fun U : Config n => fineKernel U w) := by
  refine continuous_const.matrix_mul (continuous_const.add (continuous_finset_sum _ fun μ _ => ?_))
  have c := continuous_shift w μ
  exact (continuous_const.sub (continuous_const.smul (c.add c.star))).add
    (continuous_const.matrix_mul (continuous_const.smul (c.sub c.star)))

omit [NeZero n] in
theorem summand_continuous (n k : ℕ) :
    Continuous (fun M : Op n => (signCoeff k:ℂ) • (slack M)^k) := by
  exact continuous_const.smul ((continuous_const.sub
    (continuous_const.smul (continuous_id.pow 2))).pow k)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.continuous_link
#print axioms XuGap.MagneticGrid.continuous_seam
#print axioms XuGap.MagneticGrid.continuous_color
#print axioms XuGap.MagneticGrid.continuous_shift
#print axioms XuGap.MagneticGrid.continuous_kernel
#print axioms XuGap.MagneticGrid.summand_continuous
