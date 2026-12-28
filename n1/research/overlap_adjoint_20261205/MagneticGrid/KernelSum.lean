import TaylorWalk

/-!
# Uniform second moment on the original countably supported kernel
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Finset
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaLI)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open XuGap.ActualNativeBandOperatorMoments (KOp_summable)
open XuGap.ActualNativeGlobalBand (globalWidth globalWidth_pos)
variable {α β : Type} [Fintype α] [Fintype β]
  {T : Directions (Section α)} {v : Section α} {b : ℝ}

def absoluteWeight (k : ℕ) (z : Index) : ℝ :=
  (1+indexLength z)^2 * Real.exp (globalWidth/4*indexLength z) * ‖KOp k z‖

theorem index_nonneg (z : Index) : 0 ≤ indexLength z :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem moment_nonneg : 0 ≤ secondMoment := by
  refine le_trans ?_ (KOp_weighted_uniform 0 2)
  apply tsum_nonneg
  intro z
  positivity

theorem weight_dominates (k : ℕ) (z : Index) :
    (1+indexLength z)^2 * ‖KOp k z‖ ≤ absoluteWeight k z := by
  have e : 1 ≤ Real.exp (globalWidth/4*indexLength z) :=
    Real.one_le_exp (mul_nonneg (by have := globalWidth_pos; positivity) (index_nonneg z))
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) e) (norm_nonneg _)

theorem spin_weight (k : ℕ) (r : Index → Section α) (hb : 0 ≤ b)
    (g : ∀ z, ‖r z‖ ≤ b*(1+indexLength z)^2) :
    Summable (fun z => spinOp (KOp k z) (r z)) ∧
    ‖∑' z, spinOp (KOp k z) (r z)‖ ≤ b*secondMoment := by
  have a : Summable (absoluteWeight k) := KOp_weighted_summable k 2
  have e (z : Index) : ‖spinOp (KOp k z) (r z)‖ ≤ b*absoluteWeight k z := by
    refine (spinOp_norm _ _).trans ((mul_le_mul_of_nonneg_left (g z) (norm_nonneg _)).trans ?_)
    exact (mul_comm _ _).trans_le (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (weight_dominates k z) hb)
  have t := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) e (a.mul_left b)
  refine ⟨t.of_norm, (norm_tsum_le_tsum_norm t).trans ((t.tsum_le_tsum e (a.mul_left b)).trans ?_)⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (KOp_weighted_uniform k 2) hb

def spinPath (T : Directions (Section α)) (k : ℕ) (u : Section α) (z : Index) :=
  spinOp (KOp k z) (ride T (readPath z) u)

theorem path_sum (T : Directions (Section α)) (k : ℕ) (u : Section α) :
    Summable (spinPath T k u) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) ((KOp_summable k).mul_right ‖u‖)
  exact (spinOp_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

def fullWord (T : Directions (Section α)) (k : ℕ) : Section α →ₗ[ℂ] Section α where
  toFun u := ∑' z, spinPath T k u z
  map_add' u v := by
    rw [←(path_sum T k u).tsum_add (path_sum T k v)]
    simp only [spinPath,map_add]
  map_smul' c v := by
    rw [RingHom.id_apply,←(path_sum T k v).tsum_const_smul]
    simp only [spinPath,map_smul]

theorem word_series (T : Directions (Section α)) (k : ℕ) (u : Section α) :
    HasSum (spinPath T k u) (fullWord T k u) := (path_sum T k u).hasSum

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.index_nonneg
#print axioms XuGap.MagneticGrid.moment_nonneg
#print axioms XuGap.MagneticGrid.weight_dominates
#print axioms XuGap.MagneticGrid.spin_weight
#print axioms XuGap.MagneticGrid.path_sum
#print axioms XuGap.MagneticGrid.word_series
