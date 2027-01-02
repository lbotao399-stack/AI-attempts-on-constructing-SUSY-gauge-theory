import GroupedPaths.LiftKernel

/-! Each term of the product error reads precisely the two original routes and the canonical route of their sum. The proof uses the counting area, while its positive series factors through the two first moments. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
variable {n : ℕ} [NeZero n] {α : ℝ}
variable {Ω : Type} {U : Ω → Config n} {δ : ℝ}

local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup

structure WeakChart (U : Ω → Config n) (δ : ℝ) : Prop where
  nn : 0 ≤ δ
  bound : ∀ u x j i, ‖plaquette (U u) x j i-1‖ ≤ δ

variable (F G : LiftKernel α) (h : WeakChart U δ) (x : Site n) (i j : Fin 3)

def LiftKernel.defect : Entry Ω α where
  Path := LiftVector × LiftVector
  value u p := actualProductDefect (U u) x p.1 p.2 (F.coeff p.1) (G.coeff p.2) i j
  length p := steps p.1 + steps p.2
  bound p := 2*δ*(‖F.coeff p.1‖*steps p.1)*(‖G.coeff p.2‖*steps p.2)
  len _ := add_nonneg (steps_nn _) (steps_nn _)
  nn _ := mul_nonneg (mul_nonneg (by have := h.nn; positivity)
    (mul_nonneg (norm_nonneg _) (steps_nn _))) (mul_nonneg (norm_nonneg _) (steps_nn _))
  controls u _ := product_price _ _ _ _ _ _ _ _ h.nn (h.bound u)
  finite := by
    have s := F.moment.mul_of_nonneg G.moment
      (fun _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (steps_nn _)))
      (fun _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (steps_nn _)))
    refine (s.mul_left (2*δ)).congr (fun p => ?_)
    rw [mul_add α, Real.exp_add]
    ring

theorem LiftKernel.defect_cost :
    (F.defect G h x i j).total = 2*δ*F.first*G.first := by
  have s := F.moment.mul_of_nonneg G.moment
    (fun _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (steps_nn _)))
    (fun _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (steps_nn _)))
  rw [Entry.total]
  calc
    _ = 2*δ*∑' p : LiftVector × LiftVector,
        (Real.exp (α*steps p.1)*(‖F.coeff p.1‖*steps p.1))*
        (Real.exp (α*steps p.2)*(‖G.coeff p.2‖*steps p.2)) := by
      rw [← s.tsum_mul_left]
      apply tsum_congr
      intro p
      dsimp [Entry.weight, LiftKernel.defect]
      rw [mul_add α, Real.exp_add]
      ring
    _ = _ := by
      rw [s.tsum_prod]
      simp_rw [fun b => G.moment.tsum_mul_left (Real.exp (α*steps b)*(‖F.coeff b‖*steps b))]
      rw [F.moment.tsum_mul_right]
      unfold first
      ring

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.WeakChart
#print axioms XuGap.GroupedPaths.LiftKernel.defect
#print axioms XuGap.GroupedPaths.LiftKernel.defect_cost
