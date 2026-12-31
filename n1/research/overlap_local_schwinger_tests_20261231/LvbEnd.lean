import LvbUndo

/-!
# Select a bounded number of normalized local profiles
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LocalVacuumTests

open SmoothProfiles LevelReadings VacuumTestsFree
open Function
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window} {O : Set E4} {x y : E4}
open PointProfiles Recon
variable {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}
variable {d : ℕ}

theorem kernel (R : Reference) (J : Label.dim n →ₗ[ℂ] Label) (i : Probe w) :
    ∃ K : Submodule ℂ (Label.dim n), ∀ V : Label.dim n, V ∈ K ↔
      R.S 2 (pairLabels R.o (J V) (J V)) (twice 1 i) = 0 := by
  obtain ⟨κ,hk⟩ := kernels
  obtain ⟨A,a,_⟩ := allPointVectors R.M.T
    (PointProfiles.core R.built.fields R.built.relativity.spectrum) κ hk.1
  obtain ⟨g,hg⟩ := lifts hk i
  refine ⟨LinearMap.ker (SectorMoments.column (whole R.M.T)
    (PointProfiles.dilate 1 g) (R.M.read.comp J)),fun V => ?_⟩
  rw [diagonal R.points R.built hk.1 a hg,inner_self_eq_zero]
  rfl

theorem bounded : BoundedClaim := by
  intro w O op ne inc d n R J h
  let I := {f : Probe w // Admissible O d f}
  let L := R.M.read.comp J
  choose K e using fun i : I => kernel R J i.val
  have z := criterion op ne inc d h
  have l (i : I) : LinearMap.ker L ≤ K i := by
    intro V hv
    rw [e]
    have a : J V ∈ FieldNodes.null R.G := by
      rw [← R.built.ker]
      exact hv
    exact (z V).mpr a _ i.property
  obtain ⟨s,u,b⟩ := few K (LinearMap.ker L) l ⊤ le_top
  let a : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let P := fun j => (a j).val.val
  refine ⟨s.card,P,?_,fun j => (a j).val.property,fun V => ?_⟩
  · rw [finrank_top] at u
    exact Nat.le_of_add_le_add_right (u.trans_eq L.finrank_range_add_finrank_ker.symm)
  rw [form_eq]
  constructor
  · intro k
    have c : ∀ i ∈ s, V ∈ K i := by
      intro i hi
      rw [e]
      obtain ⟨j,hj⟩ := a.surjective ⟨i,hi⟩
      have q : P j = i.val := congrArg (fun t : ↥s => t.val.val) hj
      rw [← q]
      exact all_zero R P _ k j
    exact (z V).mp fun f hf => (e ⟨f,hf⟩ V).mp (b V Submodule.mem_top c _)
  intro v
  exact Finset.sum_eq_zero fun j _ => (z V).mpr v (P j) (a j).val.property

theorem bounded_free : BoundedFreeClaim := by
  intro w O op ne inc d n R J h
  obtain ⟨m,P,k,l,t⟩ := bounded op ne inc d h.1
  exact ⟨m,P,k,l,fun V q => h.2 _ ((t _).mp q)⟩

#print axioms LocalVacuumTests.kernel
#print axioms LocalVacuumTests.bounded
#print axioms LocalVacuumTests.bounded_free
end LocalVacuumTests
