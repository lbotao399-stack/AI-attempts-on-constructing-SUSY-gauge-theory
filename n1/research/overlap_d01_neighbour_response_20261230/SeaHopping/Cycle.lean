import SeaHopping.Imaginary

/-! Trace rotation moves the Wilson modulus outside the commutator. The unequal factors need only commute with the polar unitary in the specified order. -/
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
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

open ActualU1AdmittedPolarityU01

theorem defect_star (U : Config n) : star (defect U) = -defect U := by
  rw [defect,star_sub,star_mul,star_mul,actual_chir_star,
    show star (wilsonH U) = wilsonH U from actual_wilson_hermitian U,neg_sub]

theorem jump_star (adm : gaugeDensity β U ≠ 0) : star (jump U) = -jump U := by
  rw [jump_eq adm,star_sub,star_star,neg_sub]

include h in
theorem jump_center : Commute (jump U) (center U m) := by
  rw [jump_linear h.1]
  exact central h _ (((Commute.refl _).sub_left (overlap_normal h.1)).smul_left _)

include h in
theorem jump_center_star : Commute (jump U) (star (center U m)) := by
  have e := (jump_center h).star_star
  rw [jump_star h.1] at e
  simpa only [Commute,SemiconjBy,neg_mul,mul_neg,neg_inj] using e

theorem cycle (adm : gaugeDensity β U ≠ 0) {Y : Op n} (c : Commute (rotorH U) Y) :
    Matrix.trace (defect U * Y) = Matrix.trace (absoluteH U * (jump U * Y)) := by
  rw [defect_eq adm,jump_eq adm,sub_mul,Matrix.trace_sub,mul_assoc (rotorH U),
    Matrix.trace_mul_comm (rotorH U),mul_assoc (absoluteH U) Y,← c.eq,
    sub_mul,mul_sub,Matrix.trace_sub,mul_assoc]

omit [NeZero n] in
theorem gram_trace (L Z : Op n) :
    (Matrix.trace ((star L * L) * (Z * star Z))).re = square (L * Z) := by
  rw [← product_self,product,star_mul,← mul_assoc,Matrix.trace_mul_comm (star Z * star L)]
  rw [show L*Z*(star Z*star L) = L*(Z*star Z)*star L by noncomm_ring,
    Matrix.trace_mul_comm (L*(Z*star Z))]
  simp only [mul_assoc]

#print axioms XuGap.SeaHopping.defect_star
#print axioms XuGap.SeaHopping.jump_star
#print axioms XuGap.SeaHopping.jump_center
#print axioms XuGap.SeaHopping.jump_center_star
#print axioms XuGap.SeaHopping.cycle
#print axioms XuGap.SeaHopping.gram_trace

end XuGap.SeaHopping
