import LevelFlow.LevelTest

/-! One fixed list of exactly the dimension of the pure label space. It can be chosen before either lattice parameter. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
namespace LevelFlow

variable {tr : Trajectory} {R : Renormalization tr} {d i N : ℕ} {C : Chart d}

theorem inc (d : ℕ) : Space d ≤ Label.dim d :=
  fun v e => ((pure_iff d v).mpr e).mem

instance finiteSpace (d : ℕ) : Module.Finite ℂ (Space d) :=
  Module.Finite.of_injective (Submodule.inclusion (inc d)) (Submodule.inclusion_injective _)

def size (d : ℕ) := Module.finrank ℂ (Field d)

def roster (d : ℕ) (k : Fin (size d)) : Label :=
  takeLabel d (Module.finBasis ℂ (Field d) k)

theorem exact_span (d : ℕ) : Submodule.span ℂ (Set.range (roster d)) = Space d := by
  have e : Set.range (roster d) =
      (Space d).subtype '' Set.range (Module.finBasis ℂ (Field d)) :=
    (Set.range_comp (f := Module.finBasis ℂ (Field d)) (g := (Space d).subtype))
  rw [e,Submodule.span_image,Basis.span_eq,Submodule.map_top,Submodule.range_subtype]

theorem roster_pure (d : ℕ) (k : Fin (size d)) :
    WeightTurn.PureWeight d (roster d k) := homogeneous d _

theorem fixed_iff (a : C.good) :
    records R i N C ↔ ∀ k, recorded R i N C (roster d k) := by
  refine ⟨fun h k => h _ (roster_pure _ k),fun e => by_span a (exact_span d) ?_⟩
  rintro _ ⟨k,rfl⟩
  exact e k

end LevelFlow

#print axioms LevelFlow.inc
#print axioms LevelFlow.exact_span
#print axioms LevelFlow.roster_pure
#print axioms LevelFlow.fixed_iff
