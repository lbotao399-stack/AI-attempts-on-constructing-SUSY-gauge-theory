import XuGap.ContinuumDomain

/-! Resolve the point form on two single spectral bands using its actual square partial sums. -/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem actualDiagonalPoint_singleBand (R : UnitResolution H) (F : PointForm R.pieces)
    (x : Momentum) (j k : ℕ) (u v : H) :
    F.read x ⟨R.band j u,R.band_smooth j u⟩ ⟨R.band k v,R.band_smooth k v⟩ =
      ⟪R.band j u,F.block x j k (R.band k v)⟫_ℂ := by
  apply tendsto_nhds_unique (F.resolve x _ _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j,eventually_gt_atTop k] with n hj hk
  have h (l i : ℕ) (w : H) :
      R.pieces.piece l ⟨R.band i w,R.band_smooth i w⟩ =
        if l = i then R.band i w else 0 := R.diagonal l i w
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · simp [h]
    · intro i _ hi
      rw [h i,if_neg hi,map_zero,inner_zero_right]
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro l _
    rw [h i,if_neg hi,inner_zero_left]

#print axioms XuGap.actualDiagonalPoint_singleBand
end XuGap
