import XuGap.MagneticWilson
import XuGap.OverlapContinuity
import XuGap.FullMajorana

/-!
# Quaternionic Majorana structure of the actual magnetic operator

The spin matrices, charge and slot ordering are exactly those of A.
The real matrices in the covariant shifts now contain the magnetic
transition functions and no independent spin signs.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {U : BoxGauge n} {β : ℝ}

theorem magnetic_kernel_continuous :
    Continuous (fun U : BoxGauge n => (magneticFrame U).kernel) := by
  have h (i : Fin 4) : Continuous (fun U : BoxGauge n => (magneticFrame U).direction i) := by
    have ha := magneticShift_continuous (n := n) i
    have hb := (ha.add ha.star).const_smul (1/2 : ℝ)
    have hc := (ha.sub ha.star).const_smul (1/2 : ℝ)
    exact (continuous_const.sub hb).add (continuous_const.mul hc)
  exact continuous_const.mul (continuous_const.add (continuous_finset_sum _ fun i _ => h i))

theorem magnetic_sign_continuous :
    Continuous (fun U : BoxGauge n => polarSign (magneticFrame U).kernel) :=
  continuous_polar_family magnetic_kernel_continuous (fun U => (magneticFrame U).kernel_star)

theorem magneticOverlap_continuous : Continuous (magneticOverlap (n := n)) :=
  (continuous_const.add
    (continuous_const.mul magnetic_sign_continuous)).const_smul (1/2 : ℝ)

theorem magnetic_step_reality (U : BoxGauge n) (i : Fin 4) :
    respectsJ (spinReal n) ((magneticFrame U).step i) := by
  change magneticShift U i * spinReal n = spinReal n * barBlock (magneticShift U i)
  rw [magneticShift_real]
  exact (magneticShift_liftSpin U i boxJ).eq

theorem magnetic_kernel_reality (U : BoxGauge n) :
    respectsJ (spinReal n) (magneticFrame U).kernel := by
  have h₁ := respectsJ.one (spinReal n)
  have hi (i : Fin 4) : respectsJ (spinReal n) ((magneticFrame U).direction i) := by
    have ht := magnetic_step_reality U i
    have hd := ht.adjoint spinReal_unitary
    exact (h₁.sub ((ht.add hd).scale _)).add
      ((physical_spin_reality U i).mul ((ht.sub hd).scale _))
  unfold SpinTransport.kernel SpinTransport.negativeWilson
  rw [Fin.sum_univ_four]
  exact (physical_grade_reality U).mul
    (h₁.neg.add ((((hi 0).add (hi 1)).add (hi 2)).add (hi 3)))

theorem magneticOverlap_reality (U : BoxGauge n) :
    respectsJ (spinReal n) (magneticOverlap U) := by
  have h := (magnetic_kernel_reality U).polar spinReal_unitary (magneticFrame U).kernel_star
  exact ((respectsJ.one _).add ((physical_grade_reality U).mul h)).scale _

theorem magneticOverlap_grade (U : BoxGauge n) :
    star (magneticOverlap U) * spinGrade n = spinGrade n * magneticOverlap U :=
  (magneticFrame U).half_grade

theorem magneticOverlap_charge (U : BoxGauge n) :
    (magneticOverlap U)ᵀ * chargeForm n = chargeForm n * magneticOverlap U := by
  have hh := (magneticOverlap_reality U).transpose spinReal_unitary spinReal_bar
  rw [chargeForm, mul_neg, neg_mul, ← mul_assoc, hh, mul_assoc, magneticOverlap_grade, mul_assoc]

theorem magneticOverlap_bound (hU : U ∈ magneticRegion n β) :
    ‖magneticOverlap U - 1‖ ≤ 1 := by
  have hu := (magneticFrame U).polar_unitary (magnetic_kernel_gap hU)
  have he : magneticOverlap U - 1 = (1/2 : ℝ) • ((magneticFrame U).polarStep - 1) := by
    rw [magneticOverlap, SpinTransport.halfOverlap]
    module
  rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), norm_sub_rev]
  linarith [unitary_increment_norm hu]

def magneticMajorana (U : BoxGauge n) := chargeForm n * magneticOverlap U

theorem magneticMajorana_skew (U : BoxGauge n) :
    (magneticMajorana U)ᵀ = -magneticMajorana U := by
  rw [magneticMajorana, transpose_mul, chargeForm_transpose, mul_neg, magneticOverlap_charge]

theorem magneticMajorana_continuous : Continuous (magneticMajorana (n := n)) :=
  continuous_const.mul magneticOverlap_continuous

end XuGap

#print axioms XuGap.magnetic_kernel_continuous
#print axioms XuGap.magnetic_sign_continuous
#print axioms XuGap.magneticOverlap_continuous
#print axioms XuGap.magnetic_step_reality
#print axioms XuGap.magnetic_kernel_reality
#print axioms XuGap.magneticOverlap_reality
#print axioms XuGap.magneticOverlap_grade
#print axioms XuGap.magneticOverlap_charge
#print axioms XuGap.magneticOverlap_bound
#print axioms XuGap.magneticMajorana_skew
#print axioms XuGap.magneticMajorana_continuous
