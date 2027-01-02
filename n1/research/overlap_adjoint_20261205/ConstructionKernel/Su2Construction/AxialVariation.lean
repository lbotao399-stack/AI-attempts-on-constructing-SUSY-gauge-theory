import Su2Construction.CenterIndex
import Su2Construction.Polynomial

/-! The source generator and the explicit massive action variation in
the original half-overlap normalization. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

variable {n : ℕ} [NeZero n] {B : Site n → Fin 4 → Fin 4 → ZMod 2}
  (U : Config n)

theorem axial_mass_hit (β : ℝ) (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) (m : ℝ) :
    (axialQ U)ᵀ * majoranaMatrix U m + majoranaMatrix U m * axialQ U =
      (2 * (m:ℂ)) • (charge * (1 - overlap U) * chir * (1 - overlap U)) := by
  have he : charge * (1 - overlap U) * chir * (1 - overlap U) =
      -liftSpin spinJ * (axialQ U * axialQ U) := by
    rw [charge_factor,axialQ]
    simp only [mul_assoc]
  rw [he,majorana_factor,massive_split,← mul_assoc,
    transpose_J _ (bg_axial_star U β ha) (bg_axial_fixed U β ha),
    mul_assoc,mul_assoc,← mul_add,mul_add (axialQ U),add_mul,(bg_actual_axial U β ha).anti,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm]
  rw [show (axialQ U * hermD U + (m:ℂ) • (axialQ U * axialQ U)) +
        (-(axialQ U * hermD U) + (m:ℂ) • (axialQ U * axialQ U)) =
        (2*(m:ℂ)) • (axialQ U * axialQ U) by module,Algebra.mul_smul_comm]

theorem rotation_zero : rotation U 0 = 1 := by
  simp [rotation,NormedSpace.exp_zero]

theorem rotation_tangent :
    HasDerivAt (fun t : ℝ => rotation U t) (axialQ U) 0 := by
  have h : HasDerivAt (rotation U) (axialQ U) ((0:ℝ):ℂ) := by
    simpa only [rotation,Complex.ofReal_zero,zero_smul,NormedSpace.exp_zero,one_mul] using
      hasDerivAt_exp_smul_const (axialQ U) (0:ℂ)
  have e : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa only [Complex.ofReal_one,id_eq] using (hasDerivAt_id (0:ℝ)).ofReal_comp
  simpa only [Function.comp_def,one_smul] using h.scomp 0 e

omit [NeZero n] in
theorem op_tangent_entry {F : ℝ → Op n} {X : Op n}
    (h : HasDerivAt F X 0) (i j : Slot n) :
    HasDerivAt (fun t => F t i j) (X i j) 0 := by
  let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt 0 h

theorem rotation_row (v : Slot n → ℂ) (j : Slot n) :
    HasDerivAt (fun t : ℝ => (v ᵥ* rotation U t) j) ((v ᵥ* axialQ U) j) 0 := by
  exact HasDerivAt.sum (A := fun i t => v i * rotation U (t:ℝ) i j)
    (A' := fun i => v i * axialQ U i j)
    (fun i _ => (op_tangent_entry (rotation_tangent U) i j).const_mul (v i))

theorem rotation_action (A : Op n) :
    HasDerivAt (fun t : ℝ => (rotation U t)ᵀ * A * rotation U t)
      ((axialQ U)ᵀ * A + A * axialQ U) 0 := by
  let L := (Matrix.transposeLinearEquiv (Slot n) (Slot n) ℝ ℂ).toLinearMap.toContinuousLinearMap
  have ht : HasDerivAt (fun t : ℝ => (rotation U t)ᵀ) (axialQ U)ᵀ 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 (rotation_tangent U)
  simpa only [Complex.ofReal_zero,rotation_zero,mul_one,Matrix.transpose_one,one_mul] using
    (ht.mul_const A).mul (rotation_tangent U)

end XuGap.Su2Construction
end
