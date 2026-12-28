import XuGap.FrameMatrix
import XuGap.SpeedTurn

/-!
# Transform the coordinate planes on the Euclidean sphere

Use all sixteen ordered pairs. Reversing a pair reverses the speed.
Diagonal pairs have speed zero. The redundant frame permits the
ordinary tensor square in the change of axes.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


abbrev PlanePair := Fin 4 × Fin 4

def SphereFlows.coordinate (G : SphereFlows PlanePair) :=
  ∀ i w, G.speed i w = w i.2 • euclidAxis i.1 - w i.1 • euclidAxis i.2

theorem euclid_sum_axes (x : Momentum) : (∑ a, x a • euclidAxis a) = x := by
  simp_rw [euclidAxis_eq]
  exact sum_axes x

theorem euclid_dot (x y : Momentum) : (∑ a, x a * y a) = ⟪x,y⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial,mul_comm]

theorem euclid_transpose (S : Momentum ≃ₗᵢ[ℝ] Momentum) (j k : Fin 4) :
    S (euclidAxis k) j = S.symm (euclidAxis j) k := by
  rw [← euclidAxis_inner j (S (euclidAxis k)),← S.symm.inner_map_map,LinearIsometryEquiv.symm_apply_apply,
    real_inner_comm,euclidAxis_inner]

theorem euclid_row (S : Momentum ≃ₗᵢ[ℝ] Momentum) (a b : Fin 4) :
    (∑ i, S (euclidAxis i) a * S (euclidAxis i) b) = if a = b then 1 else 0 := by
  simp_rw [euclid_transpose S,euclid_dot,S.symm.inner_map_map,euclidAxis_inner,euclidAxis_read]
  simp [eq_comm]

#print axioms XuGap.euclid_sum_axes
#print axioms XuGap.euclid_dot
#print axioms XuGap.euclid_transpose
#print axioms XuGap.euclid_row

end XuGap
