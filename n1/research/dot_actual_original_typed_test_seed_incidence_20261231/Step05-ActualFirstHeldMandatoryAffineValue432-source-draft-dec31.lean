import ActualFirstSelectedHeldWickSource432
import Mathlib.Tactic

/-! Literal selected affine/current and mean row on the same original first
held A.  The unused coordinates are not resampled and the mean sets every
centered active coordinate to zero, retaining the frozen intercept. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.Sprint19
open scoped BigOperators
variable {N : ℕ+} {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]

def actualFirstHeldAffineMean432 (A : ActualFirstHeldPhysicalCoordinates N I R)
    (k : R) : ℝ :=
  A.rows.f k + ∑ i:I, A.w.coeff A.rows k (A.w.loc i) * A.w.mean A.rows i

def actualFirstHeldAffineCurrent432 (A : ActualFirstHeldPhysicalCoordinates N I R)
    (z : A.used → ℝ) (k : R) : ℝ :=
  A.rows.f k + ∑ i:I, A.w.coeff A.rows k (A.w.loc i) *
    (A.w.mean A.rows i + (Real.sqrt A.y)⁻¹ *
      actualHeldCompletion A.used z A.unused i)

theorem actualFirstHeldAffineCurrent_sub_mean432
    (A : ActualFirstHeldPhysicalCoordinates N I R)
    (z : A.used → ℝ) (k : R) :
    actualFirstHeldAffineCurrent432 A z k - actualFirstHeldAffineMean432 A k =
      (Real.sqrt A.y)⁻¹ * ∑ i:I, A.w.coeff A.rows k (A.w.loc i) *
        actualHeldCompletion A.used z A.unused i := by
  unfold actualFirstHeldAffineCurrent432 actualFirstHeldAffineMean432
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have hcomm : (∑ i:I, A.w.coeff A.rows k (A.w.loc i) *
      ((Real.sqrt A.y)⁻¹ * actualHeldCompletion A.used z A.unused i)) =
      ∑ i:I, (Real.sqrt A.y)⁻¹ * (A.w.coeff A.rows k (A.w.loc i) *
        actualHeldCompletion A.used z A.unused i) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hcomm]
  ring

theorem actualFirstHeldAffineCurrent_read432
    (A : ActualFirstHeldPhysicalCoordinates N I R) (z : A.used → ℝ) (k : R) :
    actualFirstHeldAffineCurrent432 A z k =
      A.rows.f k + ∑ i:I, A.w.coeff A.rows k (A.w.loc i) *
        actualHeldCoordinate A.w A.rows (Real.sqrt A.y)⁻¹
          (actualHeldCompletion A.used z A.unused) (A.w.loc i) := by
  unfold actualFirstHeldAffineCurrent432
  simp only [actualHeldCoordinate_at]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldAffineCurrent_sub_mean432
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldAffineCurrent_read432
