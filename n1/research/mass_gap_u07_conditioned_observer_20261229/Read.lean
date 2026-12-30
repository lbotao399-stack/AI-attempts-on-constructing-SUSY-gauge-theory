import PairObserver.PairSum
import MovingSource

/-! One Borel reading replaces both physical endpoints of every conditioned contraction. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
variable {L : Type} [DecidableEq L] {p : Finset L → ℝ} {R : ℝ}
  (C : Catalog (centered U m) p m R)
open XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.MovingObserver
variable {k : ℕ} {B : Fine n →ₗ[ℂ] Fine k}
variable {h ε t q : ℝ}
open Finset
variable {F : Fine n →ₗ[ℂ] Fine n} {A S : ℝ}

def read (F : Fine n →ₗ[ℂ] Fine n) (v : Slot n → ℂ) :=
  row (F (column v))

include ha

theorem Catalog.read_line (hf : Readable U B m A F) (hA : 0 ≤ A)
    (I : Finset L) (hi : 0 < p I)
    (v w : Slot n → ℂ) (hw : rowSize v * rowSize w ≤ S) :
    ∑ i, ‖line U (C.cell I) v w i - line U (C.cell I) (read F v) (read F w) i‖ ≤
      6*A*S*C.price I := by
  rw [diff_sum]
  refine (C.two_rows ha v w (read F v) (read F w) I hi).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (factor_nonneg _ _ _)
  have a := mul_le_mul_of_nonneg_right (hf.2.2 v).2 (XuGap.PositiveHistory.size_nonneg w)
  have b := mul_le_mul (hf.2.2 v).1 (hf.2.2 w).2
    (XuGap.PositiveHistory.size_nonneg _) (mul_nonneg (by norm_num)
      (XuGap.PositiveHistory.size_nonneg _))
  unfold read
  linarith only [a,b,mul_le_mul_of_nonneg_left hw hA]

theorem Catalog.both_lines (hf : Readable U B m A F)
    (I : Finset L) (hi : 0 < p I)
    (v w : Slot n → ℂ) (hw : rowSize v * rowSize w ≤ S) :
    ∑ i, (‖line U (C.cell I) v w i‖ + ‖line U (C.cell I) (read F v) (read F w) i‖) ≤
      26*S*rough m I := by
  rw [sum_add_distrib]
  refine (add_le_add (C.line_sum ha I hi v w)
    (C.line_sum ha I hi (read F v) (read F w))).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (C.rough_pos I)
  have b := mul_le_mul (hf.2.2 v).1 (hf.2.2 w).1
    (XuGap.PositiveHistory.size_nonneg _) (mul_nonneg (by norm_num)
      (XuGap.PositiveHistory.size_nonneg _))
  unfold read
  linarith only [hw,b]

#print axioms PairObserver.read
#print axioms PairObserver.Catalog.read_line
#print axioms PairObserver.Catalog.both_lines

end PairObserver
end
