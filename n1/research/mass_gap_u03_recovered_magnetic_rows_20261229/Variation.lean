import Recovered.Drift

/-! Differentiate the actual microscopic ratio at fixed mesh size with both source factors moving. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)
open Metric
open scoped Classical
variable {D : Filter (ℕ × ℕ)} {x y z : MagCoord × MagCoord}
variable {m : ℕ} {p : PatchChoice}

open XuGap.MagneticFock947
open scoped ContDiff
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable {u : ℝ}


theorem pair_formula (b : Even L.side) (f g : MagCoord → ℝ) :
    testPair L f g =
      L.mass^2*cellSum L (fun i j => f (unitSite i.1)*g (unitSite j.1))/L.vac.integral := by
  rw [testPair,←normalized_mass L b,source_cells b,Complex.ofReal_re]

theorem pair_variation (b : Even L.side) (f g : ℝ → MagCoord → ℝ)
    (df dg : MagCoord → ℝ) (a : ∀ x, HasDerivAt (fun r => f r x) (df x) u)
    (c : ∀ y, HasDerivAt (fun r => g r y) (dg y) u) :
    HasDerivAt (fun r => testPair L (f r) (g r))
      (testPair L df (g u) + testPair L (f u) dg) u := by
  simp only [pair_formula b,cellSum,←add_div,←mul_add,←Finset.sum_add_distrib]
  apply HasDerivAt.div_const
  apply HasDerivAt.const_mul
  apply HasDerivAt.sum
  intro i _
  apply HasDerivAt.sum
  intro j _
  rw [←add_mul]
  exact ((a _).mul (c _)).mul_const _

#print axioms XuGap.MagneticGrid.Recovered.pair_formula
#print axioms XuGap.MagneticGrid.Recovered.pair_variation

end XuGap.MagneticGrid.Recovered
end
