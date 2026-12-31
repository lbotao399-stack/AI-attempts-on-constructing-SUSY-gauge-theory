import PatchGap.Telescoping

/-! The local direct coefficient and copied curvature value both have explicit period-independent errors in the common weak chart. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

def projectionCost (c : Fin 3) := size (E := Mat2) (F := ℝ) (coord c)

theorem projection_nn (c : Fin 3) : 0 ≤ projectionCost c :=
  by
    have q {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
        [NormedSpace ℝ F] (L : E →L[ℝ] F) : 0 ≤ size L := norm_nonneg _
    exact q (E := Mat2) (F := ℝ) (coord c)

def directCost (c : Fin 3) := projectionCost c * (4*unitCost^4*flipCost)

theorem proj_bound (c : Fin 3) (M : Mat2) : |coord c M| ≤ projectionCost c * ‖M‖ := by
  rw [← Real.norm_eq_abs]
  exact bounded (E := Mat2) (F := ℝ) (coord c) M

variable {t : ℝ} {V : Config n} {p : CurlRead n}

theorem dCurv_error (h : Weak V (loop p) t) (hs : flipCost*t ≤ 1)
    (c : Fin 3) (z : Coordinate n) :
    |dCurv V p c z - face p (spike c z)| ≤ directCost c*t := by
  rw [← flat_curl,dCurv,dCurv,← map_sub]
  refine (proj_bound c _).trans ((mul_le_mul_of_nonneg_left
    (derivative_close h hs z) (projection_nn c)).trans_eq ?_)
  rw [show (loop p).length = 4 from rfl,Nat.cast_ofNat]
  unfold directCost
  ring

theorem curvature_size (h : Weak V (loop p) t) (hs : flipCost*t ≤ 1) (c : Fin 3) :
    |curvature V p c| ≤ directCost c*t := by
  have k := coord_star c 1
  rw [star_one] at k
  have q : coord c 1 = 0 := by linarith
  rw [curvature,← word_square,← sub_zero (coord c _),← q,← map_sub]
  refine (proj_bound c _).trans ((mul_le_mul_of_nonneg_left
    (value_close h hs ((p.1,p.2.1),c)) (projection_nn c)).trans_eq ?_)
  rw [show (loop p).length = 4 from rfl,Nat.cast_ofNat]
  unfold directCost
  ring

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.projectionCost
#print axioms XuGap.PatchGap.projection_nn
#print axioms XuGap.PatchGap.directCost
#print axioms XuGap.PatchGap.proj_bound
#print axioms XuGap.PatchGap.dCurv_error
#print axioms XuGap.PatchGap.curvature_size
