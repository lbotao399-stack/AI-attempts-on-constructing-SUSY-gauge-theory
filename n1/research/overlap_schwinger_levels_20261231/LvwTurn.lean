import LvwClaim
import SorOrder
import SorCoords

/-!
# Reflection reverses the shift in each test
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

theorem turn (hr : 0 < r) (d : ℝ) (h : Test) :
    FieldNodes.theta (move r d h) = move r (-d) (FieldNodes.theta h) := by
  ext x
  rw [theta_apply,move_apply hr,move_apply hr,theta_apply]
  have e : FieldNodes.flip (r⁻¹ • x - (-d) • e0) = r⁻¹ • FieldNodes.flip x - d • e0 := by
    have a : flipE e0 = -e0 := by
      change FieldNodes.flip e0 = -e0
      have p : e0 0 = 1 := by simp [e0]
      rw [FieldNodes.flip,p,mul_one,two_smul]
      abel
    change flipE _ = r⁻¹ • flipE x - d • e0
    rw [map_sub,map_smul,map_smul,a,smul_neg,neg_smul,neg_neg]
  rw [e]

theorem turn_pair (hr : 0 < r) (f : Probe w) :
    (fun i => test (![true,false] i) (pairTests r f i)) = twice r f := by
  funext i
  fin_cases i
  · exact (turn hr 0 f.f).trans (by rw [neg_zero]; rfl)
  · rfl

theorem turn_four (hr : 0 < r) (d : ℝ) (f g : Probe w) :
    (fun i => test (![true,false,true,false] i) (fourTests r d f g i)) = timesFour r d f g := by
  funext i
  fin_cases i
  · exact turn hr d f.f
  · rfl
  · exact (turn hr (-d) g.f).trans (by rw [neg_neg]; rfl)
  · rfl

#print axioms LevelReadings.turn
#print axioms LevelReadings.turn_pair
#print axioms LevelReadings.turn_four
end LevelReadings
