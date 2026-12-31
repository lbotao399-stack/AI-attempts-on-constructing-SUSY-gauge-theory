import LvwTurn
import LvwStar
import LvcEnd

/-!
# Identify the two and four sums, with mixed derivatives independently on all slots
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

theorem pair : PairClaim := by
  intro S G o pt rf der m n w T W V P r hr
  unfold twoTest twoLevel
  refine Finset.sum_congr rfl fun j _ => ?_
  have z := expansion pt rf der T ![true,false] ![W,V] (pairTests r (P j))
    (by rw [turn_pair hr]; exact ordered_two hr _)
  rw [turn_pair hr] at z
  have e : (fun i : Fin 2 => label o (![true,false] i) (oneLabel o T (![W,V] i))) =
      PointProfiles.pairLabels o (oneLabel o T W) (oneLabel o T V) := by
    funext i
    fin_cases i <;> rfl
  rw [e] at z
  exact z

theorem four : FourClaim := by
  intro S G o pt rf der m n w T W V P r d hr hd
  unfold fourTest fourLevel
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  have h := ordered_four hr hd (P j) (P l)
  have z := expansion pt rf der T ![true,false,true,false] ![V,W,W,V] (fourTests r d (P j) (P l))
    (by rw [turn_four hr]; exact h)
  rw [turn_four hr] at z
  have e : (fun i : Fin 4 => label o (![true,false,true,false] i) (oneLabel o T (![V,W,W,V] i))) =
      ![o.star (oneLabel o T V),oneLabel o T W,o.star (oneLabel o T W),oneLabel o T V] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at z
  exact (correct_second pt rf h _ _).trans z

#print axioms LevelReadings.pair
#print axioms LevelReadings.four
end LevelReadings
