import VfsRank
import VfnEnd

/-!
# Faithful extraction through vacuum columns, bounded by the rank of the reference map
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

variable {x y : E4}
open SectorMoments (labels form Counts Width)
variable {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}

open PointProfiles Recon

theorem minimize (R : Reference) (J : Label.dim n →ₗ[ℂ] Label) :
    ∃ s : Finset Trial, s.card ≤ finrank ℂ (LinearMap.range (R.M.read.comp J)) ∧
      ∀ V, (∀ i ∈ s, R.S 2 (pairLabels R.o (J V) (J V)) (twice 1 i.2) = 0) →
        Invisible R.S R.o (J V) := by
  obtain ⟨κ,hk⟩ := kernels
  obtain ⟨A,a,_⟩ := allPointVectors R.M.T
    (PointProfiles.core R.built.fields R.built.relativity.spectrum) κ hk.1
  choose g h using fun i : Trial => lifts hk i.2
  let L := R.M.read.comp J
  let K := fun i => LinearMap.ker (SectorMoments.column (whole R.M.T)
    (PointProfiles.dilate 1 (g i)) L)
  have id (i : Trial) (V : Label.dim n) : V ∈ K i ↔
      R.S 2 (pairLabels R.o (J V) (J V)) (twice 1 i.2) = 0 := by
    rw [diagonal R.points R.built hk.1 a (h i),inner_self_eq_zero]
    rfl
  have le (i : Trial) : LinearMap.ker L ≤ K i := by
    intro V hv
    have z : R.M.read (J V) = 0 := hv
    rw [id,diagonal R.points R.built hk.1 a (h i),z]
    simp
  obtain ⟨s,l,k⟩ := few K (LinearMap.ker L) le ⊤ le_top
  refine ⟨s,?_,fun V t w f => (id ⟨w,f⟩ V).mp
    (k V (Submodule.mem_top) (fun i hi => (id i V).mpr (t i hi)) ⟨w,f⟩)⟩
  rw [finrank_top] at l
  exact Nat.le_of_add_le_add_right (l.trans_eq L.finrank_range_add_finrank_ker.symm)

#print axioms VacuumTestsFree.minimize
end VacuumTestsFree
