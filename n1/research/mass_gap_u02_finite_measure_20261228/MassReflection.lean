import XuGap.KernelPhase
import XuGap.MassOrder

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Orientation of the completed sign and reflection of the mass
-/

attribute [local instance] slot_nonzero

variable {n : ℕ} [NeZero n] {U : Config n} {P S : Op n}

theorem herm_pair (U : Config n) (β : ℝ) (ha : gaugeDensity β U ≠ 0) :
    (hermD U)ᵀ * (-liftSpin spinJ) = -liftSpin spinJ * hermD U := by
  apply transpose_J _ (actual_axial U β ha).herm
  have t := fixed_mass β U masslessTuning ha
  rwa [massive_zero,← hermD] at t

theorem raised_origin (U : Config n) (P : Op n) (p : ZeroProjection (hermD U) P) :
    charge * raised U P 0 = -liftSpin spinJ * (hermD U + axialQ U * P) := by
  rw [raised,Complex.ofReal_zero,sub_zero,one_smul,show massive U 0 = overlap U from
    massive_zero U,charge_factor,mul_assoc,mul_add,← hermD,split_chir,sub_mul,p.right,sub_zero]

variable (o : OddPlane (hermD U) (axialQ U) (-liftSpin spinJ) S P) (β : ℝ)
  (ha : gaugeDensity β U ≠ 0)
include o ha

theorem OddPlane.preserve_origin :
    (S+P)ᵀ * (charge * raised U P 0) * (S+P) = charge * raised U P 0 := by
  have l := o.form_pair (herm_pair U β ha) 1
  have t := o.keep_herm 1
  rw [completedSign,one_smul] at l t
  rw [raised_origin U P o.kernel,← mul_assoc,l,mul_assoc,mul_assoc,
    ← mul_assoc (S+P),mul_add (S+P) (hermD U),add_mul _ _ (S+P),t,o.kernel_term (actual_axial U β ha)]

theorem OddPlane.orientation (e : Even n) : (S+P).det = 1 := by
  have t := vacuum_congruence _ (S+P) (o.kernel.skew_raised β ha 0)
  rw [o.preserve_origin β ha] at t
  apply mul_left_cancel₀ (o.kernel.residual_nonzero β ha e)
  rw [mul_one]
  exact t.symm

theorem OddPlane.reverse_mass (m : ℝ) :
    (completedSign S P Complex.I)ᵀ * majoranaMatrix U m * completedSign S P Complex.I =
      majoranaMatrix U (-m) := by
  rw [majorana_factor,majorana_factor,massive_split,massive_split,← mul_assoc,
    o.form_pair (herm_pair U β ha),mul_assoc,mul_assoc,← mul_assoc (completedSign S P _),
    mul_add,add_mul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,o.keep_herm,
    o.flip_axial (actual_axial U β ha),Complex.ofReal_neg,neg_smul,smul_neg]

#print axioms XuGap.OriginalMeasure.herm_pair
#print axioms XuGap.OriginalMeasure.raised_origin
#print axioms XuGap.OriginalMeasure.OddPlane.preserve_origin
#print axioms XuGap.OriginalMeasure.OddPlane.orientation
#print axioms XuGap.OriginalMeasure.OddPlane.reverse_mass

end XuGap.OriginalMeasure
