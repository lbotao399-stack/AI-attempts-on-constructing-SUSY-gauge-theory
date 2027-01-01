import ExactContacts.IntegerShift
import ExactContacts.DetControl

/-!
# Keep the full flat kinetic determinant through the comparison
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU2FlatKinetic XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n : ℕ} [NeZero n]

theorem kinetic_anchor (g : Geometry) :
    (1/2:ℝ) ^ Fintype.card (Slot g.n) ≤ ‖(kinetic g.n).det‖ := by
  have p (i : Fin 4) : (star ((flatFrame g.n).diff i) * (flatFrame g.n).diff i).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self _
  have e := (p 1).add ((p 2).add (p 3))
  obtain ⟨T,r⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp e
  refine (integral_diff g 0).trans (Marked.compare_square (B:=T) (kinetic_unit g) ?_)
  rw [←Matrix.star_eq_conjTranspose,kinetic_gram,Fin.sum_univ_four,←r]
  simp only [Matrix.star_eq_conjTranspose,add_assoc]

end ExactContacts.Radial
