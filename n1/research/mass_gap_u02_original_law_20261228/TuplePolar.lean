import XuGap.TupleWilson

/-!
# Reindexing commutes with the continuous sign extension
-/

noncomputable section
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

def tupleStar (n : ℕ) [NeZero n] : CBlock (FullSlot n) →⋆ₐ[ℂ] Op n :=
  { (tupleOp n).toAlgHom with map_star' := tupleOp_star }

theorem tupleOp_sign (A : CBlock (FullSlot n)) (ha : IsSelfAdjoint A) :
    tupleOp n (polarSign A) = polarSign (tupleOp n A) := by
  have hc : Continuous (tupleStar n) :=
    (tupleOp n).toLinearMap.continuous_of_finiteDimensional
  have hb : IsSelfAdjoint (tupleStar n A) := by
    rw [isSelfAdjoint_iff,← map_star,ha.star_eq]
  exact (tupleStar n).map_cfc plateauSign A plateauSign_continuous.continuousOn hc ha hb

theorem tupleConfig_polar (U : BoxGauge n) :
    polarSign (wilsonH (tupleConfig n U)) =
      tupleOp n (polarSign (physicalFrame U).kernel) := by
  rw [tupleConfig_kernel,tupleOp_sign _ (physicalFrame U).kernel_hermitian]

theorem plateauSign_half {r : ℝ} (hr : 1 / 4 ≤ r ^ 2) :
    plateauSign r = if 0 < r then 1 else -1 := by
  have hb : 1/2 ≤ |r| := by nlinarith [sq_abs r,abs_nonneg r]
  rw [plateauSign,max_eq_left hb]
  split_ifs with h
  · rw [abs_of_pos h,div_self h.ne']
  · have h' : r < 0 := by
      have : r ≠ 0 := by rintro rfl; norm_num at hr
      exact lt_of_le_of_ne (le_of_not_gt h) this
    rw [abs_of_neg h',div_neg,div_self h'.ne]

end XuGap

#print axioms XuGap.tupleOp_sign
#print axioms XuGap.tupleConfig_polar
#print axioms XuGap.plateauSign_half
