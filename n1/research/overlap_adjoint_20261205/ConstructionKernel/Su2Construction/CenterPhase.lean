import Su2Construction.CenterIndex

/-! Complete the axial sign on the zero projection of the corrected
support. The raised complement fixes its orientation as in ComplementForm,
RaisedPfaffian and MassReflection. -/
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
open ActualU1AdjointAlgebraU01 ActualU1BlockShiftU01 ActualU1AdjointChordU01
open ActualU1WilsonGapAlgebraU01 ActualU1MatrixSpectralU01 ActualU1PolarityConvergenceU01
open ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n] {B : Site n → Fin 4 → Fin 4 → ZMod 2}
  {U : Config n} {P S : Op n}

theorem bg_charge_sym (p : ZeroProjection (hermD U) P) (β : ℝ)
    (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) : Pᵀ * charge = charge * P := by
  have a := bg_actual_axial U β ha
  have hf := bg_fixed_mass β U masslessTuning ha
  rw [massive_zero,← hermD] at hf
  rw [charge_factor,← mul_assoc,p.transpose _ (transpose_J _ a.herm hf),
    mul_assoc,p.chir_commute a,← mul_assoc]

theorem bg_skew_raised (p : ZeroProjection (hermD U) P) (β : ℝ)
    (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) (m : ℝ) :
    Skew (orderedMatrix (charge * raised U P m)) := by
  have c : (charge (n := n))ᵀ = -charge := by
    ext i j
    simpa only [orderedMatrix,Equiv.symm_apply_apply] using
      skew_lifted_charge n (slotOrder n i) (slotOrder n j)
  have s : (charge * P)ᵀ = -(charge * P) := by
    rw [Matrix.transpose_mul,c,mul_neg,bg_charge_sym p β ha]
  rw [raised,mul_add,Algebra.mul_smul_comm]
  intro i j
  have d : (charge * P : Op n) ((slotOrder n).symm j) ((slotOrder n).symm i) =
      -(charge * P : Op n) ((slotOrder n).symm i) ((slotOrder n).symm j) :=
    congrArg (fun M => M ((slotOrder n).symm i) ((slotOrder n).symm j)) s
  have e := bg_skew_majorana β U m ha i j
  simp only [orderedMatrix,majoranaMatrix] at e
  simp only [orderedMatrix,Matrix.add_apply,Matrix.smul_apply,d,e,smul_neg,neg_add]

attribute [local instance] slot_nonzero

theorem bg_residual_nonzero (p : ZeroProjection (hermD U) P)
    (β : ℝ) (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) (e : Even n) : residual U P 0 ≠ 0 := by
  rw [OriginalMeasure.residual,pfaffian_ne_iff _ (slot_even n) (bg_skew_raised p β ha _),ordered_unit,raised,
    Complex.ofReal_zero,sub_zero,one_smul,show massive U 0 = overlap U from massive_zero U]
  exact (charge_unit e).mul (p.raised_unit (bg_actual_axial U β ha))

theorem bg_herm_pair (U : Config n) (β : ℝ) (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) :
    (hermD U)ᵀ * (-liftSpin spinJ) = -liftSpin spinJ * hermD U := by
  apply transpose_J _ (bg_actual_axial U β ha).herm
  have t := bg_fixed_mass β U masslessTuning ha
  rwa [massive_zero,← hermD] at t

variable (o : OddPlane (hermD U) (axialQ U) (-liftSpin spinJ) S P) (β : ℝ)
  (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0})
include o ha

theorem bg_preserve_origin :
    (S+P)ᵀ * (charge * raised U P 0) * (S+P) = charge * raised U P 0 := by
  have l := o.form_pair (bg_herm_pair U β ha) 1
  have t := o.keep_herm 1
  rw [completedSign,one_smul] at l t
  rw [raised_origin U P o.kernel,← mul_assoc,l,mul_assoc,mul_assoc,
    ← mul_assoc (S+P),mul_add (S+P) (hermD U),add_mul _ _ (S+P),t,o.kernel_term (bg_actual_axial U β ha)]

theorem bg_orientation (e : Even n) : (S+P).det = 1 := by
  have t := vacuum_congruence _ (S+P) (bg_skew_raised o.kernel β ha 0)
  rw [bg_preserve_origin o β ha] at t
  apply mul_left_cancel₀ (bg_residual_nonzero o.kernel β ha e)
  rw [mul_one]
  exact t.symm

theorem bg_reverse_mass (m : ℝ) :
    (completedSign S P Complex.I)ᵀ * majoranaMatrix U m * completedSign S P Complex.I =
      majoranaMatrix U (-m) := by
  rw [majorana_factor,majorana_factor,massive_split,massive_split,← mul_assoc,
    o.form_pair (bg_herm_pair U β ha),mul_assoc,mul_assoc,← mul_assoc (completedSign S P _),
    mul_add,add_mul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,o.keep_herm,
    o.flip_axial (bg_actual_axial U β ha),Complex.ofReal_neg,neg_smul,smul_neg]

end XuGap.Su2Construction
end
