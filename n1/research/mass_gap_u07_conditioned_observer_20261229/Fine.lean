import PairObserver.Eigen
import PairObserver.Graph
import XuGap.ActualD01SpectralProjection

/-! The true SU(2) adjoint overlap at one admitted configuration. No inverse of the massless operator. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}

theorem fine_circle (h : gaugeDensity β U ≠ 0) :
    overlap U + (overlap U)ᴴ = (2:ℂ) • (overlap U * (overlap U)ᴴ) := by
  change overlap U + star (overlap U) = (2:ℂ) • (overlap U * star (overlap U))
  rw [← actual_overlap_normal β U h,actual_overlap_circle β U h,smul_smul]
  norm_num

theorem fine_mass (U : Config n) (m : ℝ) :
    massive U m = overlap U + (m:ℂ) • (1-overlap U) := by
  rw [massive, Complex.ofReal_sub,Complex.ofReal_one]
  module

theorem height_energy_eq (x : vec (Slot n)) (c : ℝ) :
    ‖act (overlap U) (act (heightProjection U c) x)‖^2 =
      c ^ 2 * ‖act (heightProjection U c) x‖^2 :=
  projected_energy (height_energy U c) x

theorem fine_commute (h : gaugeDensity β U ≠ 0) (c : ℝ) :
    heightProjection U c * overlap U = overlap U * heightProjection U c := by
  have a : Commute (inverseEnergy U) (overlap U) := by
    unfold inverseEnergy
    change _ * overlap U = overlap U * _
    rw [← Matrix.mul_assoc (overlap U),← actual_overlap_normal β U h]
  exact (energyMask_commutes U (fun x => decide (x=c^2)) _ a).eq

#print axioms PairObserver.fine_circle
#print axioms PairObserver.fine_mass
#print axioms PairObserver.height_energy_eq
#print axioms PairObserver.fine_commute

end PairObserver
end
