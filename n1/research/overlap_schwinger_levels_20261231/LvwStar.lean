import LvwClaim

/-!
# Remove a double adjoint only in a time-ordered Schwinger slot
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

theorem star_slot (pt : PointClauses S G o) (rf : ReflectionClauses S G o)
    {F : Fin k → Test} (h : TimeOrdered F) (V : Fin k → Label) (i : Fin k) :
    S k (update V i (o.star (o.star (V i)))) F = S k V F := by
  refine S_congr pt h fun x hx => ?_
  have e := rf.star_star (V i) k i V x hx
  rw [(G k x).map_update_sub,sub_eq_zero,update_eq_self] at e
  exact e

theorem correct_second (pt : PointClauses S G o) (rf : ReflectionClauses S G o)
    {F : Fin 4 → Test} (h : TimeOrdered F) (W V : Label) :
    S 4 (PointProfiles.labels o (PointProfiles.pairLabels o W V) (PointProfiles.pairLabels o W V)) F =
      S 4 ![o.star V,W,o.star W,V] F := by
  have e : PointProfiles.labels o (PointProfiles.pairLabels o W V) (PointProfiles.pairLabels o W V) =
      update ![o.star V,W,o.star W,V] 1 (o.star (o.star W)) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact star_slot pt rf h _ 1

#print axioms LevelReadings.star_slot
#print axioms LevelReadings.correct_second
end LevelReadings
