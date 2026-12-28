import XuGap.OriginalParity
import XuGap.OriginalSector

/-!
# Open index sectors of the original nonzero gauge weight

Use the continuous extension only to prove regularity, while all the
source functionals use the original weight and unextended matrix.
-/

noncomputable section
open Matrix Set
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01

variable (r : ActualU1FiniteRegulator)

def originalIndexExtension (U : r.gaugeConfig) : ℝ :=
  (chir * (1 - chargeᵀ * majoranaExtension U masslessTuning)).trace.re

def originalIndexSector (k : ℤ) : Set r.gaugeConfig :=
  {U | originalActive r U ∧ originalIndex r U = k}

theorem originalIndexExtension_continuous : Continuous (originalIndexExtension r) := by
  exact Complex.continuous_re.comp (Continuous.matrix_trace
    (continuous_const.matrix_mul (continuous_const.sub (continuous_const.matrix_mul
      (majoranaExtension_continuous masslessTuning)))))

theorem originalIndexExtension_eq (U : r.gaugeConfig) (h : originalActive r U) :
    originalIndexExtension r U = (originalIndex r U : ℝ) := by
  rw [originalIndexExtension,majoranaExtension_eq_actual r.beta _ _
    (ActualU1AdmittedPolarityU01.actual_slack_admitted r.beta U h),
    ActualFiniteSU2OverlapU01.majoranaMatrix,← Matrix.mul_assoc,
    tuple_charge_orthogonal,one_mul]
  change (chir * (1-r.actualD U)).trace.re = _
  rw [originalIndex_trace h,Complex.intCast_re]

theorem originalIndexSector_open (k : ℤ) : IsOpen (originalIndexSector r k) := by
  have he : originalIndexSector r k = {U | originalActive r U} ∩
      {U | |originalIndexExtension r U - k| < 1} := by
    ext U
    simp only [originalIndexSector,mem_inter_iff,mem_setOf_eq]
    apply and_congr_right
    intro h
    rw [originalIndexExtension_eq r U h,← Int.cast_sub,← Int.cast_abs]
    exact_mod_cast (Int.abs_lt_one_iff.trans sub_eq_zero).symm
  rw [he]
  exact (isOpen_ne_fun (tuple_density_continuous r.beta) continuous_const).inter
    (isOpen_lt ((originalIndexExtension_continuous r).sub continuous_const).abs continuous_const)

theorem originalIndexSector_odd (k : ℤ) (hk : Odd k) : originalIndexSector r k = ∅ := by
  apply Set.eq_empty_of_forall_not_mem
  intro U h
  have he := originalIndex_even h.1
  rw [show originalIndex r U = k from h.2] at he
  exact (Int.not_even_iff_odd.mpr hk) he

theorem originalIndex_bound (U : r.gaugeConfig) (h : originalActive r U) :
    |originalIndex r U| ≤ (actualU1Nullity r U : ℤ) := by
  rw [originalIndex,originalIndex_split h,abs_le]
  omega

theorem originalIndex_support {k : ℕ} (U : r.gaugeConfig) (B : Matrix (Fin k) r.slots ℂ)
    (h : originalProduct r U B ≠ 0) : |originalIndex r U| ≤ (k : ℤ) := by
  have ht := originalProduct_support r B (show U ∈ Function.support
    (fun V => originalProduct r V B) from h)
  exact (originalIndex_bound r U ht.1).trans (Int.ofNat_le.mpr ht.2)

end XuGap

#print axioms XuGap.originalIndexExtension_continuous
#print axioms XuGap.originalIndexExtension_eq
#print axioms XuGap.originalIndexSector_open
#print axioms XuGap.originalIndexSector_odd
#print axioms XuGap.originalIndex_bound
#print axioms XuGap.originalIndex_support
