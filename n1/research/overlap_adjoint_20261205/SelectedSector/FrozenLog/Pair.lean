import FrozenLog.Equivariance

/-! The same frozen value and copied link appear in every orientation. Independent left and right gauge rotations cancel at the terminal site. Reversal rotates by the inverse copied link. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {a b : Fin 3 → ℝ} {c t : ℝ}
variable (p : Profile)
open Matrix NormedSpace
variable (g : SU2)
variable {U V : SU2}

def relative (c t : ℝ) (U V : SU2) := frozen p c t (fundamental (U * V⁻¹))

theorem self (c t : ℝ) (V : SU2) : relative p c t V V = 0 := by
  rw [relative,mul_inv_cancel,fund_one,frozen,HeldChart.log_one,radial,
    smul_zero,clip,smul_zero,smul_zero,smul_zero]

theorem gauge (c t : ℝ) (U V h : SU2) :
    relative p c t (g*U*h⁻¹) (g*V*h⁻¹) = (rot g).mulVec (relative p c t U V) := by
  rw [relative,relative,show g*U*h⁻¹*(g*V*h⁻¹)⁻¹ = g*(U*V⁻¹)*g⁻¹ by group,turn]

theorem reverse (c t : ℝ) (U V : SU2) :
    relative p c t U⁻¹ V⁻¹ = -(rot V⁻¹).mulVec (relative p c t U V) := by
  rw [relative,relative,show U⁻¹*(V⁻¹)⁻¹ = V⁻¹*(U*V⁻¹)⁻¹*(V⁻¹)⁻¹ by group,
    turn,flip,mulVec_neg]

theorem plateau (hc : 0 < c) (ht : 0 < t) (small : 2*(c*t) ≤ inner)
    (V : SU2) (h : square a ≤ (c*t)^2) :
    relative p c t (link a * V) V = a := by
  rw [relative,mul_inv_cancel_right,exact_link p hc ht small h]

theorem norm_bound (hc : 0 < c) (ht : 0 < t) (U V : SU2) :
    ‖relative p c t U V‖ ≤ 2*c*t := bound p hc ht _

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.relative
#print axioms XuGap.FrozenLog.self
#print axioms XuGap.FrozenLog.gauge
#print axioms XuGap.FrozenLog.reverse
#print axioms XuGap.FrozenLog.plateau
#print axioms XuGap.FrozenLog.norm_bound
