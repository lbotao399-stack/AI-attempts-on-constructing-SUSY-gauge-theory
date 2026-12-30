import GnTotalClaim

/-!
# An isometric spectral identification yields an isometric multiplier representation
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
variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {L : Bundle T X}

theorem isometric (h : Law T g μ Q L) (i : Isometry g) :
    letI := L.normed
    letI := L.inner
    letI := L.complete
    Isometry L.mult := by
  letI := L.normed
  letI := L.inner
  letI := L.complete
  have n (f) : ‖L.mult f‖ = ‖(g.symm f).val‖ := h.2.2.2.2.2.2.2.2.2 f
  apply Isometry.of_dist_eq
  intro f k
  have j : dist (g.symm f) (g.symm k) = dist f k := by
    rw [← i.dist_eq (g.symm f) (g.symm k),g.apply_symm_apply,g.apply_symm_apply]
  rw [← j,dist_eq_norm,dist_eq_norm,← map_sub,n,map_sub]
  rfl

#print axioms SectorIntegral.isometric
end SectorIntegral
