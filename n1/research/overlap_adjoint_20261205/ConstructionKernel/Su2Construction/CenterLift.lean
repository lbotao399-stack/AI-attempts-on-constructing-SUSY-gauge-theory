import Su2Construction.CenterData

/-! Lifting a binary link changes fundamental transport. The adjoint
transport, including all four spin seams, is unchanged pointwise. -/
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

variable {n : ℕ} [NeZero n]

theorem center_zero : centerElement 0 = 1 := if_pos rfl

theorem center_one : fundamental (centerElement 1) = -1 := by
  rw [centerElement,if_neg (one_ne_zero : (1:ZMod 2) ≠ 0)]
  rfl

theorem center_binary : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

theorem center_add (b c : ZMod 2) : centerElement (b+c) = centerElement b * centerElement c := by
  rcases center_binary b with rfl|rfl
  · rw [zero_add,center_zero,one_mul]
  rcases center_binary c with rfl|rfl
  · rw [add_zero,center_zero,mul_one]
  rw [show (1+1:ZMod 2) = 0 by decide,center_zero]
  apply Subtype.ext
  apply Subtype.ext
  change (1:Mat2) = fundamental (centerElement 1 * centerElement 1)
  rw [fund_mul,center_one,neg_mul_neg,one_mul]

theorem center_square (b : ZMod 2) : centerElement b * centerElement b = 1 := by
  have h : b+b = 0 := by simpa only [ZMod.neg_eq_self_mod_two] using add_neg_cancel b
  rw [← center_add,h,center_zero]

theorem center_commute (b : ZMod 2) (X : Mat2) :
    Commute (fundamental (centerElement b)) X := by
  rcases center_binary b with rfl|rfl
  · rw [center_zero]
    exact Commute.one_left X
  rw [center_one]
  exact (Commute.one_left X).neg_left

theorem center_star (b : ZMod 2) :
    star (fundamental (centerElement b)) = fundamental (centerElement b) := by
  rw [← fund_inv,inv_eq_of_mul_eq_one_right (center_square b)]

theorem center_adjoint (b : ZMod 2) (u : SU2) : adjColor (centerElement b * u) = adjColor u := by
  rcases center_binary b with rfl|rfl
  · rw [center_zero,one_mul]
  funext i j
  simp only [adjColor,fund_mul,center_one,neg_mul,one_mul,mul_neg,star_neg,neg_mul_neg,neg_neg]

variable (η : Link n → ZMod 2) (U : Config n)

omit [NeZero n] in
theorem lift_involutive : centerLift η * (centerLift η * U) = U := by
  funext l
  simp only [Pi.mul_apply,centerLift,← mul_assoc,center_square,one_mul]

theorem lift_shift (μ : Fin 4) : shift (centerLift η * U) μ = shift U μ := by
  funext i j
  simp only [shift,Pi.mul_apply,centerLift,center_adjoint]

theorem lift_wilson : wilsonH (centerLift η * U) = wilsonH U := by
  simp only [wilsonH,wilsonX,wilsonLap,wilsonDiff,lift_shift]

theorem lift_overlap : overlap (centerLift η * U) = overlap U := by
  rw [overlap,lift_wilson,← overlap]

theorem lift_kernel (m : ℝ) : majoranaMatrix (centerLift η * U) m = majoranaMatrix U m := by
  simp only [majoranaMatrix,massive,lift_overlap]

theorem lift_word (m : ℝ) (k : ℕ) (f : Fin k → Slot n → ℂ) :
    fieldWord (centerLift η * U) m k f = fieldWord U m k f := by
  simp only [fieldWord,lift_kernel]

end XuGap.Su2Construction
end
