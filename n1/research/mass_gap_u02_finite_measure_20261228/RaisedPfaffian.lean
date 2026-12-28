import XuGap.ComplementForm
import XuGap.VacuumSign

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The fixed-order Pfaffian on a raised complement
-/

open XuGap.ActualU1SourceWellDefinedU01

variable {n : ℕ} [NeZero n] {U : Config n} {P : Op n}

def residual (U : Config n) (P : Op n) (m : ℝ) :=
  pfaffianOrdered (slotCount n) (orderedMatrix (charge * raised U P m))

theorem residual_continuous (U : Config n) (P : Op n) : Continuous (residual U P) := by
  have c : Continuous (fun m => charge * raised U P m) := by
    simp only [raised,mul_add,Algebra.mul_smul_comm]
    exact (mass_continuous U).add ((continuous_const.sub Complex.continuous_ofReal).smul
      continuous_const)
  apply orderedWord_continuous (slotCount n) 0
    (fun m => orderedMatrix (charge * raised U P m)) (fun _ j => Fin.elim0 j) _ continuous_const
  apply continuous_matrix
  intro i j
  exact (continuous_apply _).comp ((continuous_apply _).comp c)

theorem ZeroProjection.skew_raised (p : ZeroProjection (hermD U) P) (β : ℝ)
    (ha : gaugeDensity β U ≠ 0) (m : ℝ) :
    Skew (orderedMatrix (charge * raised U P m)) := by
  have c : (charge (n := n))ᵀ = -charge := by
    ext i j
    simpa only [orderedMatrix,Equiv.symm_apply_apply] using
      skew_lifted_charge n (slotOrder n i) (slotOrder n j)
  have s : (charge * P)ᵀ = -(charge * P) := by
    rw [Matrix.transpose_mul,c,mul_neg,p.charge_sym β ha]
  rw [raised,mul_add,Algebra.mul_smul_comm]
  intro i j
  have d : (charge * P : Op n) ((slotOrder n).symm j) ((slotOrder n).symm i) =
      -(charge * P : Op n) ((slotOrder n).symm i) ((slotOrder n).symm j) :=
    congrArg (fun M => M ((slotOrder n).symm i) ((slotOrder n).symm j)) s
  have e := skew_majorana β U m ha i j
  simp only [orderedMatrix,majoranaMatrix] at e
  simp only [orderedMatrix,Matrix.add_apply,Matrix.smul_apply,d,e,smul_neg,neg_add]

attribute [local instance] slot_nonzero

theorem ZeroProjection.residual_nonzero (p : ZeroProjection (hermD U) P)
    (β : ℝ) (ha : gaugeDensity β U ≠ 0) (e : Even n) : residual U P 0 ≠ 0 := by
  rw [residual,pfaffian_ne_iff _ (slot_even n) (p.skew_raised β ha _),ordered_unit,raised,
    Complex.ofReal_zero,sub_zero,one_smul,show massive U 0 = overlap U from massive_zero U]
  exact (charge_unit e).mul (p.raised_unit (actual_axial U β ha))

#print axioms XuGap.OriginalMeasure.residual_continuous
#print axioms XuGap.OriginalMeasure.ZeroProjection.skew_raised
#print axioms XuGap.OriginalMeasure.ZeroProjection.residual_nonzero

end XuGap.OriginalMeasure
