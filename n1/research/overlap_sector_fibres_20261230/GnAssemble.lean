import GnAll
import GnNullAll
import GnCompletion
import GnMultiplier
import GnScale
import GnCommute

/-!
# The completion of the section space carries every continuous spectral multiplier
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
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {μ : Measure X}

theorem law_of (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (h : Sections T g μ Q) (L : Bundle T X)
    (p : ∀ u, L.U (L.read u) = realize g u)
    (m : letI := L.normed
         letI := L.inner
         letI := L.complete
         ∀ f, L.mult f = multiplier g L.U f) : Law T g μ Q L := by
  letI := L.normed
  letI := L.inner
  letI := L.complete
  letI := r.2.1
  have j := all_good h
  have t (f z) : L.U (L.mult f z) = (g.symm f).val (L.U z) := by
    rw [m,multiplier_through]
  refine ⟨fun u v => (j u v).1,fun u => continuous_length (j u u),?_,?_,?_,
    apply_mul Q,?_,?_,t,?_⟩
  · intro u v
    rw [← L.U.inner_map_map,p,p,(j u v).2]
  · intro u
    rw [← L.U.norm_map,p,norm_realize (j u u)]
  · intro u
    have e : L.read u = 0 ↔ L.U (L.read u) = 0 := by
      rw [← map_zero L.U,L.U.injective.eq_iff]
    rw [e,p,null_sections s b r (j u u)]
  · intro A f
    rw [p,on_basic]
  · intro f u
    apply L.U.injective
    rw [t,p,p,realize_mul]
  · intro f
    rw [m,multiplier_norm]

theorem assemble (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (h : Sections T g μ Q) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (q : Code T X →ₗ[ℂ] K) (d : DenseRange q) (U : K ≃ₗᵢ[ℂ] T.H)
    (p : ∀ u, U (q u) = realize g u) : ∃ L, Law T g μ Q L := by
  let L : Bundle T X := ⟨K,q,d,U,multiplier g U⟩
  exact ⟨L,law_of s b r h L p (fun _ => rfl)⟩

theorem integral_space : GlobalClaim := by
  intro T X t c m b S g μ s a r Q h
  apply completion (realize g) (dense g s)
  intro K n i k q d U p
  exact assemble s a r h K q d U p

#print axioms SectorIntegral.law_of
#print axioms SectorIntegral.assemble
#print axioms SectorIntegral.integral_space
end SectorIntegral
