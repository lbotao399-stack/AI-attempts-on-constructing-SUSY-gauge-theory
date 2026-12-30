import PairObserver.InverseRows
import PairObserver.Dual

/-! Simultaneous replacement of two arbitrary physical rows before summing absolute values over both height indices. -/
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
variable (v w v' w' : Slot n → ℂ)

def changeCost (U : Config n) (A : Op n) (v w v' w' : Slot n → ℂ) :=
  ∑ i, ∑ j, ‖entry (native U) A (input v) (output w) i j -
    entry (native U) A (input v') (output w') i j‖

omit [NeZero n] in
theorem input_diff : input (v - v') = input v - input v' := by
  rw [input,star_sub]
  rfl

omit [NeZero n] in
theorem output_diff : output (w - w') = output w - output w' := by
  exact map_sub _ (embed w) (embed w')

theorem move_rows (A : Op n) :
    changeCost U A v w v' w' ≤
      variation (native U) A (input (v-v')) (output w) +
      variation (native U) A (input v') (output (w-w')) := by
  rw [changeCost,variation,variation,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [input_diff,output_diff, sub_eq_sub_add_sub _ _
    (entry (native U) A (input v') (output w) i j)]
  refine (norm_add_le _ _).trans_eq ?_
  simp only [entry,act,map_sub,inner_sub_left,inner_sub_right]
  exact add_comm _ _

include ha

theorem Catalog.two_rows (I : Finset L) (hi : 0 < p I) :
    changeCost U (C.cell I) v w v' w' ≤
      (rowSize ((v-v') ᵥ* (massive U m)⁻¹) * rowSize w +
        rowSize v' * rowSize ((w-w') ᵥ* (massive U m)⁻¹)) * C.price I := by
  obtain ⟨a⟩ := C.old I hi
  have h := sea_commutes ha C.mass
  have t := charged_var (U:=C.U I) (J:=C.J I) (native U) (input (v-v')) (output w) h
  have r := charged_right (native U) (input v') (output (w-w')) h
    C.mass C.mirror a.left a.right
  rw [output_norm] at t
  rw [input_norm] at r
  rw [add_mul]
  refine (move_rows v w v' w' _).trans (add_le_add (t.trans ?_) (r.trans ?_))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (left_center ha C.mass _) (XuGap.PositiveHistory.size_nonneg _))
      (factor_nonneg _ _ _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (right_center ha C.mass _) (XuGap.PositiveHistory.size_nonneg _))
    (factor_nonneg _ _ _)

#print axioms PairObserver.changeCost
#print axioms PairObserver.input_diff
#print axioms PairObserver.output_diff
#print axioms PairObserver.move_rows
#print axioms PairObserver.Catalog.two_rows

end PairObserver
end
