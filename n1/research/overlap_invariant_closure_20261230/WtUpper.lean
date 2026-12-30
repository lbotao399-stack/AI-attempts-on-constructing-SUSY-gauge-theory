import WtPair
import WtCorners

/-!
# Weak closure retains both support conditions and the form identity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


variable {E : T.H → T.U.smooth} {z y : T.H →L[ℂ] T.H}

theorem upper (s : Seed T) (a : Graded T) (p : Projection T E)
    (h : WOT T E z) : Corner T z := by
  refine ⟨?_,?_,?_⟩
  · intro v
    have eq : (proj T (z v) : T.H) = z v := by
      apply ext_inner_left ℂ
      intro w
      rw [proj_adj]
      exact transfer h _ _ _ _ fun y q => by
        rw [← proj_adj,self ((poly_corner s a p q).1 _)]
    exact eq ▸ fixed_proj (T := T) (z v)
  · intro w
    have eq : (proj T (z.adjoint w) : T.H) = z.adjoint w := by
      apply ext_inner_left ℂ
      intro v
      rw [proj_adj,ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right]
      have k := transfer h w (proj T v) w v fun y q => by rw [trim (poly_corner s a p q)]
      simpa only [inner_conj_symm] using congrArg conj k
    exact eq ▸ fixed_proj (T := T) (z.adjoint w)
  · intro A r D t d v w hv hw
    exact transfer h _ _ _ _ fun y q => (poly_corner s a p q).2.2 A r D t d v w hv hw

#print axioms InvariantClosure.upper
end InvariantClosure
