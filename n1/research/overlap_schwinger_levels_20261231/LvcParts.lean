import LvcSlot
import LvcGrid

/-!
# All partial expansions preserve strict time ordering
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

def patch {X : Type} (p : Finset (Fin k)) (γ : Fin k → Index) (x : Fin k → X)
    (y : Fin k → Index → X) (i : Fin k) : X :=
  if i ∈ p then y i (γ i) else x i

theorem patch_insert {X : Type} (p : Finset (Fin k)) (i : Fin k) (a : Index)
    (γ : Fin k → Index) (x : Fin k → X) (y : Fin k → Index → X) :
    patch (insert i p) (update γ i a) x y = update (patch p γ x y) i (y i a) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [patch]
  simp [patch,hj]

def fieldList (o : Ops) (T : Components n) (b : Fin k → Bool) (V : Fin k → Label.dim n)
    (p : Finset (Fin k)) (γ : Fin k → Index) : Fin k → Label :=
  patch p γ (fun i => label o (b i) (oneLabel o T (V i)))
    (fun i a => label o (b i) (T a (V i)))

def testList (b : Fin k → Bool) (h : Fin k → Test) (p : Finset (Fin k))
    (γ : Fin k → Index) : Fin k → Test :=
  patch p γ (fun i => test (b i) (h i)) (fun i a => test (b i) (pd a (h i)))

theorem smaller (b : Bool) (a : Index) (h : Test) :
    tsupport (test b (pd a h)) ⊆ tsupport (test b h) := by
  cases b
  · exact dts_supp _ _
  exact theta_mono (dts_supp _ _)

theorem ordered_list (b : Fin k → Bool) (h : Fin k → Test)
    (e : TimeOrdered (fun i => test (b i) (h i))) (p : Finset (Fin k)) (γ : Fin k → Index) :
    TimeOrdered (testList b h p γ) := by
  have a (i : Fin k) : tsupport (testList b h p γ i) ⊆ tsupport (test (b i) (h i)) := by
    rw [testList,patch]
    split
    · exact smaller _ _ _
    exact subset_rfl
  exact ⟨fun i => (e.1 i).of_isClosed_subset (isClosed_tsupport _) (a i),
    fun i j ij x hx y hy => e.2 i j ij x (a i hx) y (a j hy)⟩

#print axioms LevelReadings.patch
#print axioms LevelReadings.patch_insert
#print axioms LevelReadings.fieldList
#print axioms LevelReadings.testList
#print axioms LevelReadings.smaller
#print axioms LevelReadings.ordered_list
end LevelReadings
