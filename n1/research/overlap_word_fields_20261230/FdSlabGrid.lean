import FdSlabClaim
import EbYEnd
import FdTraceEnd
import FdOsEnd

/-!
# The uniform dyadic estimate implies the spatial two-sided bound and the real-time field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection
namespace FieldReconstruction
variable {T : Theory} {I : Type}
variable {E : I → T.U.smooth} {J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ}
variable {B : T.U.BorelCalculus} {C : ℝ≥0 → I → I}

theorem dyadic_grid : DyadicGridClaim := by
  intro T B I C E J s a r b V
  obtain ⟨j,N,D,p,q⟩ := b V
  obtain ⟨_,_,-,h⟩ := grid_control j
  refine ⟨j,N+1,N+1,3 * D * (2^(N+1) : ℝ)^2,by positivity,fun g x y => ?_⟩
  refine (SlabTransfer.sharp B C E s a r _ _ N (mul_nonneg p (h g).2.2.1)
    (q g) x y).trans_eq ?_
  ring

theorem slab_core (d : Dense (Submodule.span ℂ (Set.range fun i => (E i : T.H)) : Set T.H))
    (a : ShiftedWords B C E) : Core T (Submodule.span ℂ (Set.range E)) := by
  rw [← lift_span E (fun i => (E i : T.H)) (fun _ => rfl)]
  refine (span_core B _ d ?_).2
  intro t h i
  have e := a ⟨t,h.le⟩ h i
  change B.read (heat t) (E i) = _ at e
  rw [e]
  exact Submodule.subset_span ⟨_,rfl⟩

theorem dyadic_field : DyadicFieldClaim := by
  intro T B I C E J s d a r b j k
  have p := dyadic_grid B C E J s a r b
  exact ⟨p,trace_estimate p,spatial_field E J s (slab_core d a) p j k⟩

#print axioms FieldReconstruction.dyadic_grid
#print axioms FieldReconstruction.slab_core
#print axioms FieldReconstruction.dyadic_field
end FieldReconstruction
