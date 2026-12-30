import XuGap.WardImbalanceContinuous
import XuGap.WardImbalancePath

/-!
# Orient the polynomial even if the massless vacuum vanishes
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
open XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardImbalance

variable {n : ℕ} [NeZero n]

variable (U : Config n) (m : ℝ)

theorem start_value (a b : ℂ) :
    value U a b 0 = vacuum U 1 := by
  rw [value,current,perturbed,zero_smul,sub_zero,mul_one,vacuum,unit_mass_matrix]

theorem graded_diagonal (t : ℝ) :
    (current U m m t).det = (majoranaMatrix U (1-t*(1-m))).det := by
  rw [current_det,majoranaMatrix,Matrix.det_mul,source,weighted_same,
    sub_mul,Algebra.smul_mul_assoc,one_mul,massive]
  push_cast
  apply congrArg (fun Z : Op n => (charge (n := n)).det * Z.det)
  module

theorem weight_diagonal (e : Even n) {β : ℝ} (hu : gaugeDensity β U ≠ 0)
    (hm : 0 < m) :
    weight U m m = vacuum U m := by
  let w (t : ℝ) := 1-t*(1-m)
  have hw : Continuous w := by unfold w; fun_prop
  have h : value U m m ((1:ℝ):ℂ) = vacuum U (w 1) := by
    refine same_path (f := fun t => value U m m t) (g := fun t => vacuum U (w t))
      (value_cont U continuous_const continuous_const Complex.continuous_ofReal)
      ((vacuum_continuous U).comp hw) ?_ ?_ ?_
    · intro t _
      rw [value_square U hu,vacuum_square U hu,graded_diagonal]
    · intro t ht
      apply vacuum_nonzero _ _ _ e hu
      unfold w
      by_cases h : m ≤ 1
      · have hl := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr h)
        linarith
      have hl := mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr (le_of_not_ge h))
      linarith
    · simp [w,start_value]
  simpa [weight,w] using h

#print axioms XuGap.WardImbalance.start_value
#print axioms XuGap.WardImbalance.graded_diagonal
#print axioms XuGap.WardImbalance.weight_diagonal

end XuGap.WardImbalance
