import SmpClaim

/-!
# Lifting to the original labels in each filtered space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits ReconstructedSectors Module
namespace SectorTests

variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {C : Central M.T} {A : Set (Sample M.T)}

def restrictRead (b : Built S G o M) (n : ℕ) : Label.dim n →ₗ[ℂ] M.T.dim n :=
  (M.read.comp (Label.dim n).subtype).codRestrict (M.T.dim n) fun v => by
    rw [b.dim]
    exact ⟨v.val,v.property,rfl⟩

theorem onto (b : Built S G o M) (n : ℕ) : Function.Surjective (restrictRead b n) := by
  rintro ⟨v,hv⟩
  rw [b.dim] at hv
  obtain ⟨w,hw,rfl⟩ := hv
  exact ⟨⟨w,hw⟩,rfl⟩

theorem lift_equiv (b : Built S G o M) {n : ℕ} (e : Coeff n ≃ₗ[ℂ] M.T.dim n) :
    ∃ L : Coeff n →ₗ[ℂ] Label.dim n, ∀ w, restrictRead b n (L w) = e w := by
  obtain ⟨s,h⟩ := (restrictRead b n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (onto b n))
  exact ⟨s.comp e.toLinearMap,fun w => DFunLike.congr_fun h (e w)⟩

#print axioms SectorTests.restrictRead
#print axioms SectorTests.onto
#print axioms SectorTests.lift_equiv
end SectorTests
