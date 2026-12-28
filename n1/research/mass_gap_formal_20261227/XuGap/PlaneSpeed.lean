import XuGap.PlaneTensor

/-!
# Coordinate speeds supply the real adjoint law
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


theorem planeTensor_second (x y w : Momentum) :
    (∑ a : Fin 4, ∑ b : Fin 4, (x a*y b) • (w a • euclidAxis b)) = ⟪x,w⟫_ℝ • y := by
  rw [Finset.sum_comm]
  simp_rw [mul_comm (x _)]
  exact planeTensor_first y x w

variable {G : SphereFlows PlanePair} (h : G.coordinate) (S : Momentum ≃ₗᵢ[ℝ] Momentum)

include h in
theorem SphereFlows.coordinate.rotate (i : PlanePair) (w : Momentum) :
    S (G.speed i w) = ∑ a, planeTensor S a i • G.speed a (S w) := by
  unfold SphereFlows.coordinate at h
  simp only [h i w,map_sub,map_smul,Fintype.sum_prod_type,planeTensor,h,smul_sub,
    Finset.sum_sub_distrib]
  rw [planeTensor_first,planeTensor_second,S.inner_map_map,S.inner_map_map,
    euclidAxis_inner,euclidAxis_inner]

def SphereFlows.coordinate.turn : SpeedTurn G S where
  adj := planeTensor S
  change := h.rotate S
  orthogonal a b := by
    rw [planeTensor_orthogonal]
    split <;> simp_all

#print axioms XuGap.planeTensor_second
#print axioms XuGap.SphereFlows.coordinate.rotate

end XuGap
