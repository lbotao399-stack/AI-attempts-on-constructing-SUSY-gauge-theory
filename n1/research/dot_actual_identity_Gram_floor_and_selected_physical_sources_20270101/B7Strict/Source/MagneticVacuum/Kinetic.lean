import MagneticVacuum.Common
import MagneticVacuum.Gram

/-! Sum the four positive semidefinite terms before imposing the kernel condition. -/

noncomputable section
set_option maxHeartbeats 3000000
open Filter Topology MeasureTheory LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU2GaugeMass LatticeDag.Periodic
open scoped Matrix Matrix.Norms.L2Operator
namespace MagneticVacuum

open scoped ComplexOrder

theorem kinetic_zero (g : Geometry) (v : Slot g.n → ℂ) (h : kinetic g.n *ᵥ v = 0) : v = 0 := by
  let D := (flat g.n).diff
  let G := fun i => star (D i) * D i
  have pos (i) : (G i).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have s : (∑ i, G i) *ᵥ v = 0 := by
    rw [show ∑ i, G i = star (kinetic g.n) * kinetic g.n from kinetic_gram.symm,
      ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have e : (∑ i, star v ⬝ᵥ ((G i) *ᵥ v)) = 0 := by
    have t := congrArg (fun y => star v ⬝ᵥ y) s
    simpa only [Fin.sum_univ_four, Matrix.add_mulVec, dotProduct_add, dotProduct_zero] using t
  refine common_kernel g v fun i => ?_
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (pos i).dotProduct_mulVec_nonneg v)).mp e i (Finset.mem_univ i)
  exact (Matrix.conjTranspose_mul_self_mulVec_eq_zero (D i) v).mp
    (((pos i).dotProduct_mulVec_zero_iff v).mp hi)

theorem kinetic_unit (g : Geometry) : IsUnit (kinetic g.n) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w he
  apply sub_eq_zero.mp
  exact kinetic_zero g _ (by rw [Matrix.mulVec_sub, he, sub_self])

end MagneticVacuum

#print axioms MagneticVacuum.kinetic_zero
#print axioms MagneticVacuum.kinetic_unit
