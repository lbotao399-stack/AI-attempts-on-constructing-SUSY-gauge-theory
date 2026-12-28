import XuGap.OrderedReality

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# No positive-mass zeros on the admitted configurations
-/

open scoped Matrix.L2OpNorm
variable {n : ℕ}

theorem ordered_unit (A : Op n) : IsUnit (orderedMatrix A) ↔ IsUnit A := by
  change IsUnit (Matrix.reindex (slotOrder n) (slotOrder n) A) ↔ IsUnit A
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.isUnit_iff_isUnit_det,Matrix.det_reindex_self]

attribute [local instance] slot_nonzero

variable [NeZero n]

theorem charge_unit (e : Even n) : IsUnit (charge (n := n)) := by
  rw [← ordered_unit,← pfaffian_ne_iff _ (slot_even n) (skew_lifted_charge n),
    charge_orientation e]
  exact one_ne_zero

variable (β : ℝ) (U : Config n) (m : ℝ)

theorem vacuum_detects_unit (e : Even n) (ha : gaugeDensity β U ≠ 0) :
    vacuum U m ≠ 0 ↔ IsUnit (massive U m) := by
  rw [vacuum,pfaffian_ne_iff _ (slot_even n) (skew_majorana β U m ha),ordered_unit,
    majoranaMatrix,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul,IsUnit.mul_iff,
    ← Matrix.isUnit_iff_isUnit_det,← Matrix.isUnit_iff_isUnit_det]
  exact and_iff_right (charge_unit e)

theorem unitary_factor (ha : gaugeDensity β U ≠ 0) :
    star (chir * polarity (wilsonH U)) * (chir * polarity (wilsonH U)) = 1 := by
  rw [star_mul,chir_star,polarity_star β U ha,mul_assoc,← mul_assoc chir,chir_sq,one_mul,
    polarity_sq β U ha]

theorem mass_decomposition (hm : 0 < m) :
    massive U m = (((1+m)/2:ℝ):ℂ) •
      (1 - (((m-1)/(1+m):ℝ):ℂ) • (chir * polarity (wilsonH U))) := by
  have ht : (1+m:ℝ) ≠ 0 := by positivity
  have he : ((1+m)/2:ℝ) * ((m-1)/(1+m)) = (m-1)/2 := by field_simp; ring
  unfold massive overlap
  rw [smul_sub,smul_smul,smul_smul,← Complex.ofReal_mul,he]
  push_cast
  module

theorem massive_unit (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) : IsUnit (massive U m) := by
  rw [mass_decomposition U m hm, Algebra.smul_def]
  refine IsUnit.mul (IsUnit.map _ (isUnit_iff_ne_zero.mpr ?_))
    (isUnit_one_sub_of_norm_lt_one ?_)
  · exact_mod_cast (show (1+m)/2 ≠ 0 by positivity)
  · rw [norm_smul,XuGap.ActualU1MatrixSpectralU01.unitary_norm _ (unitary_factor β U ha),
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 1+m by linarith)]
    rw [div_lt_one (by linarith), abs_lt]
    constructor <;> linarith

theorem vacuum_nonzero (e : Even n) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) :
    vacuum U m ≠ 0 :=
  (vacuum_detects_unit β U m e ha).mpr (massive_unit β U m ha hm)

#print axioms XuGap.OriginalMeasure.ordered_unit
#print axioms XuGap.OriginalMeasure.charge_unit
#print axioms XuGap.OriginalMeasure.vacuum_detects_unit
#print axioms XuGap.OriginalMeasure.unitary_factor
#print axioms XuGap.OriginalMeasure.mass_decomposition
#print axioms XuGap.OriginalMeasure.massive_unit
#print axioms XuGap.OriginalMeasure.vacuum_nonzero

end XuGap.OriginalMeasure
