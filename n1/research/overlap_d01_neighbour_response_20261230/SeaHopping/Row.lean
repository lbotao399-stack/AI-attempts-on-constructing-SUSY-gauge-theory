import SeaHopping.Monomial

/-! One gamma entry and the actual seam-twisted link suffice. Norm and continuity are for the original profiles before overlap dressing. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n]

def walkRow (μ : Fin 4) (j : Slot n) : Config n → Row n :=
  phase μ j.2.1 • SeaRoots.segment (.edge j.1 μ) (otherSpin μ j.2.1) j.2.2

theorem walk_cont (μ : Fin 4) (j : Slot n) : Continuous (walkRow μ j) :=
  show Continuous (fun U => phase μ j.2.1 • SeaRoots.segment (.edge j.1 μ)
    (otherSpin μ j.2.1) j.2.2 U) from
    (continuous_const (y:=phase μ j.2.1)).smul (segment_cont _ _ _)

theorem walk_unit (μ : Fin 4) (j : Slot n) (U : Config n) :
    ‖col (walkRow μ j U)‖ = 1 := by
  have h := SeaGeometry.segment_unit (.edge j.1 μ) (otherSpin μ j.2.1) j.2.2 U
  rw [walkRow,Pi.smul_apply,col_scale,norm_smul,phase_unit,one_mul]
  nlinarith [norm_nonneg (col (SeaRoots.segment (.edge j.1 μ) (otherSpin μ j.2.1) j.2.2 U))]

theorem walk_root (μ : Fin 4) (j : Slot n) : Rooted (j.1,j.2.2) (walkRow μ j) :=
  scaled _ (segment_root _ _ _)

omit [NeZero n] in
theorem row_gamma (μ : Fin 4) (j k : Slot n) :
    liftSpin (gammaSpin μ) j k =
      if (j.1,otherSpin μ j.2.1,j.2.2) = k then phase μ j.2.1 else 0 := by
  rcases k with ⟨y,l,b⟩
  by_cases e : j.1 = y <;> by_cases f : otherSpin μ j.2.1 = l <;>
    by_cases g : j.2.2 = b <;> simp [liftSpin,spin_formula,e,f,g]

theorem forward_row (U : Config n) (μ : Fin 4) (j : Slot n) :
    forward U μ j = walkRow μ j U := by
  funext k
  rw [forward,Matrix.mul_apply,walkRow,Pi.smul_apply,first_step,Pi.smul_apply,smul_eq_mul]
  simp only [row_gamma,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

#print axioms XuGap.SeaHopping.walkRow
#print axioms XuGap.SeaHopping.walk_cont
#print axioms XuGap.SeaHopping.walk_unit
#print axioms XuGap.SeaHopping.walk_root
#print axioms XuGap.SeaHopping.row_gamma
#print axioms XuGap.SeaHopping.forward_row

end XuGap.SeaHopping
