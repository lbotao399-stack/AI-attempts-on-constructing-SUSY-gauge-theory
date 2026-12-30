import XuGap.SeaAdjoint
import XuGap.SeaChiral
import XuGap.SeaResolved

/-!
# Positive compulsory chiral cost on the actual sea

The result is for the unscaled centered line. Multiplication by the
undivided vacuum or by 1-m is deliberately separate.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (hm : 0 < m) (l : Line n)

def compulsory (m : ℝ) := m * (len (l.row ᵥ* green U m))^2

include hm

theorem positive_compulsory : 0 ≤ compulsory U l m :=
  mul_nonneg hm.le (sq_nonneg _)

include ha

theorem paid_pair :
    l.sign * bilinear (green U m) l.row (partner l.row) = (compulsory U l m : ℂ) := by
  have e := congrArg (evalRow l.row) (green_real_row U ha hm)
  rw [map_add,diagonal_adjoint l _ (green_chir U ha hm),← two_mul,eval_scale,
    ← len_row,mul_assoc] at e
  rw [pair_diagonal,compulsory,Complex.ofReal_mul]
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) e

theorem paid_heights (H : Heights (square U)) :
    l.sign * ∑ x ∈ H.points, entry U H l.row (partner l.row) (green U m) x =
      (compulsory U l m : ℂ) := by
  rw [entry_total,← Matrix.vecMul_vecMul,← Matrix.dotProduct_mulVec]
  exact paid_pair U ha hm l

#print axioms XuGap.Measured.Sea.compulsory
#print axioms XuGap.Measured.Sea.positive_compulsory
#print axioms XuGap.Measured.Sea.paid_pair
#print axioms XuGap.Measured.Sea.paid_heights

end XuGap.Measured.Sea
