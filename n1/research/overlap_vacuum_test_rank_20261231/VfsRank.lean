import VfsClaim

/-!
# Each newly chosen probe loses at least one dimension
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

theorem few {E I : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (K : I → Submodule ℂ E) (C : Submodule ℂ E) (k : ∀ i, C ≤ K i)
    (p : Submodule ℂ E) (h : C ≤ p) :
    ∃ s : Finset I, s.card + finrank ℂ C ≤ finrank ℂ p ∧
      ∀ x ∈ p, (∀ i ∈ s, x ∈ K i) → ∀ i, x ∈ K i := by
  classical
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    by_cases e : ∀ i, p ≤ K i
    · exact ⟨∅,by simpa using Submodule.finrank_mono h,fun _ hx _ i => e i hx⟩
    push_neg at e
    obtain ⟨i,hi⟩ := e
    have a : p ⊓ K i < p := lt_of_le_of_ne inf_le_left fun r => hi (inf_eq_left.mp r)
    obtain ⟨s,b,g⟩ := ih _ a (le_inf h (k i))
    refine ⟨insert i s,?_,fun x hx t => g x ⟨hx,t i (Finset.mem_insert_self _ _)⟩
      (fun j hj => t j (Finset.mem_insert_of_mem hj))⟩
    have l := Submodule.finrank_lt_finrank_of_lt a
    have w := Finset.card_insert_le i s
    omega

#print axioms VacuumTestsFree.few
end VacuumTestsFree
