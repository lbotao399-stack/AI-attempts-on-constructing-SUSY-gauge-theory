import AmOddZero
import AmPaired
import AmCompSpec

/-!
# Physical oddness forces vanishing of the invariant matrix
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {X Y A D : Module.End ℂ T.U.smooth}
variable {B C : T.H →L[ℂ] T.H}

theorem proj_unique {E : T.H → T.U.smooth} (p : Projection T E) : E = proj T := by
  funext v
  apply Subtype.ext
  apply fixed_eq (p v).1 (fixed_proj v)
  intro w hw
  exact ((p v).2 w hw).trans (test_proj hw v).symm

theorem no_odd (s : Seed T) (a : Graded T) (p : X ∈ localPoly T)
    (f : ∀ v : T.U.smooth, T.U.lor (-1) (X v) =
      -(X ⟨T.U.lor (-1) v,PoincareRep.lor_mem v.2 (-1)⟩ : T.H))
    (u : T.U.smooth) (hu : Fixed T u) : proj T (X u) = 0 := by
  obtain ⟨Y,r,e⟩ := dual s p
  have l : lo T (-1) * X = -(X * lo T (-1)) := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (f v)
  have m : twist T X = -X := by
    rw [twist,l]
    have j : -(X * lo T (-1)) * lo T (-1) = -(X * lo T (-1) * lo T (-1)) := by
      ext v
      simp
    rw [j,mul_assoc,square,mul_one]
  have o := odd_zero s a p r e hu
  simp [negative,positive,m] at o
  exact o

#print axioms MixedVacuum.proj_unique
#print axioms MixedVacuum.no_odd
end MixedVacuum
