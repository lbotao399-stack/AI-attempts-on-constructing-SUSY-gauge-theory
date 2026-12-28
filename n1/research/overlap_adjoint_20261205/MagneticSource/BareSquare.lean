import BareCollar

/-!
# The actual twisted plaquette with the central sign removed from the action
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
open XuGap.NativePTransitions947 (Mat U gamma)
open XuGap.NativePSU2947 (SU SU_mul SU_inv gamma_SU)
open XuGap.ActualU1GaugeAdmissionU01 (fundamental_trace_le)
variable [NeZero n]

theorem cover_special (A : Config n) (x : Site n) (i j : Fin 4) :
    SU (coverSquare A x i j) := by
  refine SU_mul (SU_mul (SU_mul (special_link _) ?_) (SU_inv ?_)) (SU_inv (special_link _))
  · exact SU_mul (SU_mul (gamma_SU _) (special_link _)) (SU_inv (gamma_SU _))
  · exact SU_mul (SU_mul (gamma_SU _) (special_link _)) (SU_inv (gamma_SU _))

theorem continuous_square (x : Site n) (i j : Fin 4) :
    Continuous (fun A : Config n => (coverSquare A x i j:Mat)) := by
  have e (y : Site n) (d : Fin 4) :
      Continuous (fun A : Config n => fundamental (A (y,d))) :=
    continuous_link.comp (continuous_apply _)
  have val (u : SU2) : (unitaryLink u : Mat) = fundamental u := rfl
  have starval (u : SU2) : ((unitaryLink u)⁻¹:U).val = star (fundamental u) := rfl
  simp only [coverSquare,_root_.mul_inv_rev,inv_inv,Units.val_mul,val,starval]
  simp only [←mul_assoc (gamma (wind x j):Mat)]
  exact (((e _ _).matrix_mul ((continuous_const.matrix_mul (e _ _)).matrix_mul
    continuous_const)).matrix_mul ((continuous_const.matrix_mul (e _ _).star).matrix_mul
      continuous_const)).matrix_mul (e _ _).star

theorem cover_price (A : Config n) (x : Site n) (i j : Fin 4) (β : ℝ) (p : 0 ≤ β) :
    0 ≤ plaquetteWeight β (coverSquare A x i j:Mat) ∧
    plaquetteWeight β (coverSquare A x i j:Mat) ≤ Real.exp β := by
  have b := fundamental_trace_le (special _ (cover_special A x i j))
  change traceReal (coverSquare A x i j:Mat) ≤ 2 at b
  have h := collar_unit (coverSquare A x i j:Mat)
  refine ⟨mul_nonneg (Real.exp_pos _).le h.1,?_⟩
  unfold plaquetteWeight
  refine (mul_le_of_le_one_right (Real.exp_pos _).le h.2).trans (Real.exp_le_exp.mpr ?_)
  nlinarith

theorem cover_meas (x : Site n) (i j : Fin 4) (β : ℝ) :
    Measurable (fun A : Config n => plaquetteWeight β (coverSquare A x i j:Mat)) := by
  have a := continuous_square x i j
  exact (continuous_const.mul (Complex.continuous_re.comp a.matrix_trace)).measurable.exp.mul
    (collar_meas a)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cover_special
#print axioms XuGap.MagneticGrid.continuous_square
#print axioms XuGap.MagneticGrid.cover_price
#print axioms XuGap.MagneticGrid.cover_meas
