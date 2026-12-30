import VaNormalize

/-!
# The values lie in the compressed commutant and lift isometrically
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

variable {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} {E : T.H → T.U.smooth}

theorem adjoint_value (s : Seed T) (p : Projection T E) (q : Values T E z) (V : T.L) :
    z (T.star V) = (z V).adjoint := by
  obtain ⟨k,_,h,d⟩ := unit_test
  rw [proj_unique p] at q
  have e : IsAdj (T.field V k) (T.field (T.star V) k) := s.field_star V k k d
  have a : z V = compOp e := ContinuousLinearMap.ext (normalized_test q h V)
  rw [a,comp_star]
  exact ContinuousLinearMap.ext (normalized_test q h _)

theorem corner_value (s : Seed T) (a : Graded T) (p : Projection T E)
    (q : Values T E z) (V : T.L) : Corner T (z V) := by
  obtain ⟨k,c,h,d⟩ := unit_test
  rw [proj_unique p] at q
  have e : IsAdj (T.field V k) (T.field (T.star V) k) := s.field_star V k k d
  have u : z V = compOp e := ContinuousLinearMap.ext (normalized_test q h V)
  rw [u]
  exact compressed_corner s a (field_poly T V k c) e

theorem odd_value (s : Seed T) (a : Graded T) (p : Projection T E)
    (q : Values T E z) (V : T.L) (d : T.par V = -V) : z V = 0 := by
  obtain ⟨k,c,h,_⟩ := unit_test
  have g (v : T.U.smooth) : T.U.lor (-1) (T.field V k v) =
      -(T.field V k ⟨T.U.lor (-1) v,PoincareRep.lor_mem v.2 (-1)⟩ : T.H) := by
    rw [a.rotate,d,map_neg,LinearMap.neg_apply,LinearMap.neg_apply,Submodule.coe_neg]
  apply ContinuousLinearMap.ext
  intro v
  rw [normalized_test q h,(compressed s a E p).1 _ (field_poly T V k c) g _ (p v).1]
  rfl

theorem algebra : AlgebraClaim := by
  intro T s a E p z q V
  have k := corner_value s a p q V
  refine ⟨k,adjoint_value s p q V,odd_value s a p q V,?_⟩
  obtain ⟨Z,⟨f,u,_⟩,_⟩ := isometry s _ k
  exact ⟨Z,⟨f,u⟩,fun _ r => lift_unique s r.1 f⟩

#print axioms SectorValue.adjoint_value
#print axioms SectorValue.corner_value
#print axioms SectorValue.odd_value
#print axioms SectorValue.algebra
end SectorValue
