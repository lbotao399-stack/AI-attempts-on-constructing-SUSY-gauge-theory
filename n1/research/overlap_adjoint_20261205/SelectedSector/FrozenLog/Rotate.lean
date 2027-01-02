import FrozenLog.Clip

/-! The real adjoint matrix carries the unscaled Pauli combination into the conjugated Lie matrix and preserves exactly the squared length used by the profile. -/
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

theorem dot (a : Fin 3 → ℝ) : square a = a ⬝ᵥ a := by
  simp only [square,dotProduct,pow_two]

theorem invariant (a : Fin 3 → ℝ) : square ((rot g).mulVec a) = square a := by
  rw [dot,dot,dotProduct_mulVec,vecMul_mulVec,PatchGap.orthogonal,vecMul_one]

theorem rotate_lie (a : Fin 3 → ℝ) :
    lie ((rot g).mulVec a) = PatchGap.wrap g g (lie a) := by
  change (∑ i, ((rot g).mulVec a i) • colorBasis i) =
    fundamental g * (∑ i, a i • colorBasis i) * star (fundamental g)
  simp only [mulVec,dotProduct,Finset.sum_smul,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc,adjoint_expand,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,← smul_smul]
  rfl

theorem radial_turn (c t : ℝ) (a : Fin 3 → ℝ) :
    radial p c t ((rot g).mulVec a) = (rot g).mulVec (radial p c t a) := by
  simp only [radial,clip,mulVec_smul,invariant,square_scale]

theorem radial_flip (c t : ℝ) (a : Fin 3 → ℝ) :
    radial p c t (-a) = -radial p c t a := by
  simp only [radial,clip,smul_neg,square_neg]

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.dot
#print axioms XuGap.FrozenLog.invariant
#print axioms XuGap.FrozenLog.rotate_lie
#print axioms XuGap.FrozenLog.radial_turn
#print axioms XuGap.FrozenLog.radial_flip
