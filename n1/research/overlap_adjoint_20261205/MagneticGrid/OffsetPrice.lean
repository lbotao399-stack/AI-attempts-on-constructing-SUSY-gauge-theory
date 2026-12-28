import PermutationPrice

/-!
# Norm control of each translated spin kernel in the site inner product
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)

variable {n : ℕ} [NeZero n]
open XuGap.ActualMagneticSignedPaths (Step stepVector axisBlocks)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp)
variable {A B : Config n} {r C : ℝ}

def multiplier (k : ℕ) (z : Index) (v : Fiber) : Fiber :=
  asSite.symm (fun j => toSpin (KOp k z (readColor j v)))

theorem multiplier_sub (k : ℕ) (z : Index) (v w : Fiber) :
    multiplier k z v - multiplier k z w = multiplier k z (v-w) := by
  apply PiLp.ext
  intro j
  change toSpin (KOp k z (readColor j v)) - toSpin (KOp k z (readColor j w)) =
    toSpin (KOp k z (readColor j (v-w)))
  rw [map_sub,map_sub,map_sub]

theorem multiplier_norm (k : ℕ) (z : Index) (v : Fiber) :
    ‖multiplier k z v‖ ≤ ‖KOp k z‖*‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change ‖toSpin (KOp k z (fromSpin (v j)))‖^2 ≤ _
  rw [toSpin.norm_map,←mul_pow]
  have a := (KOp k z).le_opNorm (fromSpin (v j))
  rw [fromSpin.norm_map] at a
  exact pow_le_pow_left₀ (norm_nonneg _) a _

def offset (k : ℕ) (A : Config n) (v : Fields n) (z : Index) : Fields n :=
  asSite.symm fun x => multiplier k z (along A (asSite v) (shortest (winding z)) x)

omit [NeZero n] in
theorem perm_bound (v w : Fields n) (σ : Equiv.Perm (Site n))
    (hc : 0 ≤ C) (b : ∀ x, ‖w x‖ ≤ C*‖v (σ x)‖) : ‖w‖ ≤ C*‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,
    ←Equiv.sum_comp σ (fun x => ‖v x‖^2),Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => (pow_le_pow_left₀ (norm_nonneg _) (b x) 2).trans_eq
    (mul_pow _ _ _)

theorem offset_norm (k : ℕ) (A : Config n) (v : Fields n) (z : Index) :
    ‖offset k A v z‖ ≤ ‖KOp k z‖*‖v‖ := by
  apply perm_bound v _ (moveBy (shortest (winding z))) (norm_nonneg _)
  intro x
  have e := multiplier_norm k z (along A (asSite v) (shortest (winding z)) x)
  rw [along_norm] at e
  exact e

theorem offset_chord (p : actionPrice C) (hc : 0 ≤ C) (hr : 0 ≤ r) (h : nearby A B r)
    (k : ℕ) (v : Fields n) (z : Index) :
    ‖offset k A v z - offset k B v z‖ ≤ ‖KOp k z‖*(C*r*indexLength z)*‖v‖ := by
  have hl : 0 ≤ indexLength z := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply perm_bound v _ (moveBy (shortest (winding z))) (by positivity)
  intro x
  let l := shortest (winding z)
  change ‖multiplier k z (along A (asSite v) l x) - multiplier k z (along B (asSite v) l x)‖ ≤ _
  rw [multiplier_sub,mul_assoc]
  refine (multiplier_norm _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have q := along_chord p hc h (asSite v) (shortest (winding z)) x
  rw [shortest_length,reflected_length] at q
  exact q

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.multiplier_sub
#print axioms XuGap.MagneticGrid.multiplier_norm
#print axioms XuGap.MagneticGrid.perm_bound
#print axioms XuGap.MagneticGrid.offset_norm
#print axioms XuGap.MagneticGrid.offset_chord
