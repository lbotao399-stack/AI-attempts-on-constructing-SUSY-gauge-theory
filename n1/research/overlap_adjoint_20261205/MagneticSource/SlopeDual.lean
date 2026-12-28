import SlopeLift

/-!
# The dual graph and the two contracted equations
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {P F : Submodule ℂ E}

theorem Slope.dual_target (T : Slope P F) (v : E) :
    LinearMap.adjoint T.X v ∈ LinearMap.range (plusRead P F) := by
  rw [←orthogonal_orthogonal (LinearMap.range (plusRead P F)),mem_orthogonal]
  intro w hw
  rw [LinearMap.adjoint_inner_right,T.kill _ hw,inner_zero_left]

theorem Slope.dual_plus (T : Slope P F) (v : E) : LinearMap.adjoint T.X v ∈ P :=
  read_into P F (T.dual_target v)

theorem Slope.dual_graph (T : Slope P F) (v : E) :
    (Pᗮ.orthogonalProjection v:E) - LinearMap.adjoint T.X v ∈ Fᗮ := by
  rw [mem_orthogonal]
  intro u hu
  rw [inner_sub_right,LinearMap.adjoint_inner_right]
  have b : T.X u = T.X (P.orthogonalProjection u) := by
    conv_lhs => rw [←T.expansion u hu,map_add,T.nil,add_zero]
  rw [b,←Pᗮ.inner_orthogonalProjection_left_eq_right,orthogonalProjection_orthogonal]
  have a : u-(P.orthogonalProjection u:E) = T.X (P.orthogonalProjection u) := by
    exact sub_eq_iff_eq_add'.mpr (T.expansion u hu).symm
  simp only [a,sub_self]

theorem Slope.first (T : Slope P F) (v : E) :
    ‖Fᗮ.orthogonalProjection (T.X v)‖ ≤ ‖v‖ := by
  let R := LinearMap.range (plusRead P F)
  have a := orthogonalProjection_eq_zero_iff.mpr (F.le_orthogonal_orthogonal (T.take v))
  rw [map_add,add_eq_zero_iff_eq_neg'] at a
  rw [a,norm_neg]
  exact (projection_contraction _ _).trans (projection_contraction R v)

theorem Slope.second (T : Slope P F) (v : E) :
    ‖F.orthogonalProjection (LinearMap.adjoint T.X v)‖ ≤ ‖v‖ := by
  have a := orthogonalProjection_eq_zero_iff.mpr (T.dual_graph v)
  rw [map_sub,sub_eq_zero] at a
  rw [←a]
  exact (projection_contraction _ _).trans (projection_contraction _ v)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Slope.dual_target
#print axioms XuGap.MagneticGrid.Slope.dual_plus
#print axioms XuGap.MagneticGrid.Slope.dual_graph
#print axioms XuGap.MagneticGrid.Slope.first
#print axioms XuGap.MagneticGrid.Slope.second
