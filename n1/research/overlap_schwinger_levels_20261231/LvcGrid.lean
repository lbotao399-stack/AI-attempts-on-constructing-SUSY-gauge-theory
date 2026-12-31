import LvcClaim

/-!
# Partial assignments of multi-indices without multiplicity factors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LevelReadings

open SmoothProfiles
open scoped BigOperators
open Function
variable {r d : ℝ} {w : Window} {m n k : ℕ}
variable {S : Schwinger} {G : Points} {o : Ops}

def choices (n : ℕ) (p : Finset (Fin k)) : Finset (Fin k → Index) :=
  Fintype.piFinset fun i => if i ∈ p then multi n else {0}

theorem choices_empty (n k : ℕ) : choices n (∅ : Finset (Fin k)) = {0} := by
  ext γ
  simp [choices,Fintype.mem_piFinset,funext_iff]

theorem choices_all (n k : ℕ) :
    choices n (Finset.univ : Finset (Fin k)) = Fintype.piFinset (fun _ => multi n) := by
  simp [choices]

theorem choices_insert (n : ℕ) {p : Finset (Fin k)} {i : Fin k} (hi : i ∉ p)
    (F : (Fin k → Index) → ℂ) :
    (∑ γ ∈ choices n (insert i p), F γ) =
      ∑ γ ∈ choices n p, ∑ a ∈ multi n, F (update γ i a) := by
  rw [← Finset.sum_product (f := fun q : (Fin k → Index) × Index => F (update q.1 i q.2))]
  refine Finset.sum_bij' (fun γ _ => (update γ i 0,γ i)) (fun q _ => update q.1 i q.2)
    ?_ ?_ ?_ ?_ ?_
  · intro γ hγ
    have t := Fintype.mem_piFinset.mp hγ
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩
    · intro j
      by_cases e : j = i
      · subst j; simp [hi]
      simpa [e] using t j
    simpa using t i
  · intro q hq
    obtain ⟨a,b⟩ := Finset.mem_product.mp hq
    have t := Fintype.mem_piFinset.mp a
    refine Fintype.mem_piFinset.mpr fun j => ?_
    by_cases e : j = i
    · subst j; simpa using b
    simpa [e] using t j
  · intro γ _
    simp only [update_idem,update_eq_self]
  · rintro ⟨γ,u⟩ h
    have zero : γ i = 0 := by
      have a := Fintype.mem_piFinset.mp (Finset.mem_product.mp h).1 i
      simpa [hi] using a
    simp only [update_idem,update_self,← zero,update_eq_self]
  · intro γ _
    simp only [update_idem,update_eq_self]

#print axioms LevelReadings.choices
#print axioms LevelReadings.choices_empty
#print axioms LevelReadings.choices_all
#print axioms LevelReadings.choices_insert
end LevelReadings
