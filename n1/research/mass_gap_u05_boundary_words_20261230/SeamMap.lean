import TwistedVacuum.HighHalf
import ThermalWords.Cells

/-! All spin seams, including the forward edge wrapping around the normal direction, survive the mirror. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}

theorem seam_invariant (x : Site n) (a : Fin 4) :
    spinSeam (back a x) a = spinSeam x a := by
  unfold spinSeam back
  rw [reflected_val,forward_val]
  have h := (coord x a).isLt
  split_ifs <;> first | rfl | omega

omit [NeZero n] in
theorem seam_real (x : Site n) (a : Fin 4) : star (spinSeam x a) = spinSeam x a := by
  unfold spinSeam
  split <;> simp

theorem mirror_side (U : Config n) (x : Site n) (h : μ ≠ a) :
    dressed ∅ (mirror a U) μ x = dressed ∅ U μ (reflect a x) := by
  simp [dressed,mirror_tangent _ _ _ h,spinSeam,coord_reflect,h.symm]

theorem mirror_across (U : Config n) (x : Site n) (a : Fin 4) :
    dressed ∅ (mirror a U) a x = star (dressed ∅ U a (back a x)) := by
  simp only [dressed,Finset.not_mem_empty,if_false,mirror_normal,adjoint_inverse,
    star_smul,seam_invariant,seam_real]

#print axioms BoundaryWords.seam_invariant
#print axioms BoundaryWords.seam_real
#print axioms BoundaryWords.mirror_side
#print axioms BoundaryWords.mirror_across

end BoundaryWords
end
