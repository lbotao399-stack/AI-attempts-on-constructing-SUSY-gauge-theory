import ChargeLimit.IRMesh
import ChargeLimit.IRCoefficient

/-! Pullback of the exact kernel to the relative external variable. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Annulus (axis index)
open Screening (mesh mesh_pos)
open Propagator (momentum)
variable {N : ℕ+} {k : Lattice N}

lemma curve_eq (k : Lattice N) (i j : Fin 4) (s : ℝ) :
    curve i j (rad k) (omega k) s = rad k ^ 2 *
      Screening.realKernel i (momentum k) (momentum k + offset j (rad k * s)) := by
  rw [curve,model,reduced_eq _ (rad_pos k).ne',placement,
    show (omega k + s • axis j).ofLp = (omega k).ofLp + (s • axis j).ofLp from rfl,
    smul_add,placement,axis_offset,Screening.offset_smul]

lemma centered (k : Lattice N) (i j : Fin 4) :
    Screening.even (curve i j (rad k) (omega k)) (ratio k) =
      rad k^2 * Screening.center i j (momentum k) (mesh N) := by
  simp only [Screening.even,Screening.center,curve_eq,mul_neg,multiply,mul_zero]
  ring

lemma factor (k : Lattice N) (i j : Fin 4) :
    Annulus.lead i j (index k) = ratio k^4 * Annulus.lead i j (omega k) :=
  Annulus.homogeneous i j (index k) (ratio_pos k)

lemma cost_eq (k : Lattice N) :
    (rad k + ratio k) * ratio k ^ 4 =
      mesh N * (1/‖index k‖^3) + 1/‖index k‖^5 := by
  have hn := (size_pos k).ne'
  rw [rad,ratio]
  field_simp

end ChargeLimit.Infrared
