import SmpClaim
import MfiEnd
import RnkSize

/-!
# Readout rank, free rank and the frame upper bound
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

theorem rank_identity (b : Built S G o M) (n : ℕ) :
    finrank ℂ (M.T.dim n) + finrank ℂ ↥(LinearMap.ker M.read ⊓ Label.dim n) =
      finrank ℂ (Label.dim n) := by
  have h := (M.read.comp (Label.dim n).subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    finrank_comap_subtype,← b.dim] at h
  exact h

theorem cap (F : Frame freeM M.T) (n : ℕ) :
    finrank ℂ (M.T.dim n) ≤ finrank ℂ (Coeff n) := by
  have h := LinearJets.dimension n
  rw [(F.J n 0).finrank_eq]
  simp only [Free.X,finrank_euclideanSpace_fin,Coeff,finrank_pi,Fintype.card_fin,count]
  omega

theorem lower_iff (b : Built S G o M) :
    NullBound M ↔ ∀ n, finrank ℂ (Coeff n) ≤ finrank ℂ (M.T.dim n) := by
  simp only [NullBound,Coeff,finrank_pi,Fintype.card_fin,count]
  apply forall_congr'
  intro n
  have h := rank_identity b n
  omega

#print axioms SectorTests.rank_identity
#print axioms SectorTests.cap
#print axioms SectorTests.lower_iff
end SectorTests
