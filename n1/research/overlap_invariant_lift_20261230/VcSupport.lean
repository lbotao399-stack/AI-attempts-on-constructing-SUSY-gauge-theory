import VcZimage
import VcCompressedCorner
import VcStar
import VcReconstruction

/-!
# Characterize the corner by pointwise commutation with the generators
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}

variable {z y B C : T.H →L[ℂ] T.H}
variable {A D X Y : Module.End ℂ T.U.smooth}

theorem commutes_with (s : Seed T) (k : Corner T z) (p : A ∈ localPoly T) (d : IsAdj A D) :
    z.comp (compOp d) = (compOp d).comp z := by
  obtain ⟨Y,r,e⟩ := dual s p
  have f : D = Y := IsAdj.unique (T := T) (X := A) (Y := D) (Z := Y) d e
  subst D
  ext v
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    comp_apply,comp_apply,trim k,move k p r e (fixed_proj v)]
  have h : act k (proj T v) = proj T (z v) := by
    apply Subtype.ext
    exact (trim k _).trans (self (k.1 v)).symm
  rw [h]

#print axioms VacuumCorner.commutes_with
end VacuumCorner
