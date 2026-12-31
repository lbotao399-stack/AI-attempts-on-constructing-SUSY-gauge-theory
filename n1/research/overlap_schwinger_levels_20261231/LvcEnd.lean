import LvcParts

/-!
# Simultaneous expansion in every slot, for words of arbitrary length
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

theorem patch_empty {X : Type} (γ : Fin k → Index) (x : Fin k → X) (y : Fin k → Index → X) :
    patch ∅ γ x y = x := by
  funext i
  simp [patch]

theorem patch_full {X : Type} (γ : Fin k → Index) (x : Fin k → X)
    (y : Fin k → Index → X) :
    patch Finset.univ γ x y = fun i => y i (γ i) := by
  funext i
  simp [patch]

theorem partial_sum (pt : PointClauses S G o) (rf : ReflectionClauses S G o)
    (der : DerivativeClause G o) (T : Components n) (b : Fin k → Bool)
    (V : Fin k → Label.dim n) (h : Fin k → Test)
    (e : TimeOrdered (fun i => test (b i) (h i))) (p : Finset (Fin k)) :
    S k (fun i => label o (b i) (oneLabel o T (V i))) (fun i => test (b i) (h i)) =
      ∑ γ ∈ choices n p, S k (fieldList o T b V p γ) (testList b h p γ) := by
  induction p using Finset.induction_on with
  | empty => simp [choices_empty,fieldList,testList,patch_empty]
  | @insert i p hi ih =>
    rw [ih,choices_insert n hi]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have a : testList b h p γ i = test (b i) (h i) := if_neg hi
    have v : fieldList o T b V p γ i = label o (b i) (oneLabel o T (V i)) := if_neg hi
    have q := expand_slot pt rf der T (V i) (fieldList o T b V p γ)
      (ordered_list b h e p γ) i (b i) (h i) a
    rw [← v,update_eq_self] at q
    simpa only [fieldList,testList,patch_insert] using q

theorem expansion : ExpansionClaim := by
  intro S G o pt rf der n k T b V h e
  have z := partial_sum pt rf der T b V h e Finset.univ
  simpa only [choices_all,fieldList,testList,patch_full,words] using z

#print axioms LevelReadings.patch_empty
#print axioms LevelReadings.patch_full
#print axioms LevelReadings.partial_sum
#print axioms LevelReadings.expansion
end LevelReadings
