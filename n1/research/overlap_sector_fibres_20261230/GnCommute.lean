import GnRead

/-!
# The synthesis map commutes with multiplication by every continuous function
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum SectorGNS
namespace SectorIntegral
variable {T : Theory} {X : Type} [TopologicalSpace X]

variable {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
variable {Q : X → Fiber T}

theorem realize_mul (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (f : C(X,ℂ)) (u : Code T X) :
    realize g (mulCode T f u) = (g.symm f).val (realize g u) := by
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero]
  | add u v i j => rw [map_add,map_add,i,j,map_add,map_add]
  | single a c =>
    rw [mulCode,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,realize,
        Finsupp.linearCombination_single,Finsupp.linearCombination_single,map_smul,map_mul]
    rfl

#print axioms SectorIntegral.realize_mul
end SectorIntegral
