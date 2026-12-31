import SmpRank
import SmpMap
import MnuEnd
import MnuScale

/-!
# Any separating table decodes lifted coordinates up to the sharp rank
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

theorem to_columns (b : Built S G o M) (F : Frame freeM M.T)
    (d : NullBound M) (h : FiniteTests C) : ColumnTests M C := by
  obtain ⟨A,ca,hc,r,a,p⟩ := h
  refine ⟨A,ca,hc,fun n => ?_⟩
  letI := b.spaces.dim_finite n
  let e : Coeff n ≃ₗ[ℂ] M.T.dim n :=
    LinearEquiv.ofFinrankEq _ _ (((lower_iff b).mp d n).antisymm (cap F n))
  obtain ⟨L,l⟩ := lift_equiv b e
  refine ⟨L,fun t k => ?_⟩
  let φ := (LinearMap.proj t : Coeff n →ₗ[ℂ] ℂ).comp e.symm.toLinearMap
  let B := Module.finBasis ℂ (Coeff n × ℂ)
  let P := fun j => (restrictRead b n (L (B j).1),(B j).2)
  have g : ∀ j, φ (P j).1 = (B j).1 t := by
    intro j
    change e.symm (restrictRead b n (L (B j).1)) t = _
    rw [l,LinearEquiv.symm_apply_apply]
  have q := dense_menu b.spaces a ca p P φ k
  simp only [g,Batch] at q
  simp only [Report,failure_sum]
  exact q

#print axioms SectorTests.to_columns
end SectorTests
