import SeaTranslations.SpinAxis
import SeaTranslations.SpinMove

/-! Convert a Clifford relation into an action on the spin matrices, leaving the spatial shift unchanged. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ}

def spin (v : Normal) : BasisMove n :=
  liftMove (reflectSpin v) (by rw [reflect_star,reflect_square])
    (by rw [reflect_star,reflect_square])

theorem spin_charge [NeZero n] (v : Normal) : PreservesCharge (spin (n:=n) v) :=
  lift_charge (reflect_charge v)

theorem spin_shift [NeZero n] (v : Normal) (U : Config n) (i : Fin 4) :
    (spin v).actOp (shift U i) = shift U i := spin_fixed _ _

theorem spin_swap (v : Normal) (i j : Fin 4)
    (h : v.A * gammaSpin i = -(gammaSpin j * v.A)) :
    (spin (n:=n) v).actOp (liftSpin (gammaSpin i)) = liftSpin (gammaSpin j) := by
  apply lifted_action
  rw [reflectSpin,smul_mul_assoc,mul_smul_comm,mul_assoc,h,mul_neg,← mul_assoc,
    grading_gamma,neg_mul,neg_neg,mul_assoc]

theorem spin_orthogonal {μ i : Fin 4} (h : i ≠ μ) :
    (spin (n:=n) (clifford μ)).actOp (liftSpin (gammaSpin i)) = liftSpin (gammaSpin i) :=
  spin_swap _ _ _ (gamma_cliff μ i h.symm)

theorem spin_parallel (μ : Fin 4) :
    (spin (n:=n) (clifford μ)).actOp (liftSpin (gammaSpin μ)) = -liftSpin (gammaSpin μ) := by
  rw [← liftSpin_neg]
  apply lifted_action
  change reflectSpin (clifford μ) * gammaSpin μ = -(gammaSpin μ) * reflectSpin (clifford μ)
  rw [reflectSpin]
  change (Complex.I • (gradingSpin * gammaSpin μ)) * gammaSpin μ = _
  rw [smul_mul_assoc,mul_smul_comm,neg_mul,← mul_assoc (gammaSpin μ),grading_gamma,neg_mul]
  rfl

#print axioms XuGap.SeaTranslations.spin
#print axioms XuGap.SeaTranslations.spin_charge
#print axioms XuGap.SeaTranslations.spin_shift
#print axioms XuGap.SeaTranslations.spin_swap
#print axioms XuGap.SeaTranslations.spin_orthogonal
#print axioms XuGap.SeaTranslations.spin_parallel

end XuGap.SeaTranslations
