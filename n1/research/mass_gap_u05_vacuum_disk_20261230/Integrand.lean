import SeaDisk.MassLine
import BoundaryWords.ReferenceExpectation

/-! The mass response is the average of polynomials of degree at most half the slot count. Integer samples include the zero mass and do not redefine the gauge weight. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory Polynomial
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}

def density (β : ℝ) (U : Config n) : ℂ[X] := by
  letI : NeZero (slotCount n) := ⟨slots_ne n⟩
  exact C (gaugeDensity β U : ℂ) *
    pfLine (orderedMatrix (charge * overlap U)) (orderedMatrix (charge * (1-overlap U)))
      (pairCount n)

theorem density_degree (β : ℝ) (U : Config n) : (density β U).natDegree ≤ pairCount n := by
  letI : NeZero (slotCount n) := ⟨slots_ne n⟩
  exact (natDegree_C_mul_le _ _).trans (pf_degree _ _ _)

theorem density_value (β : ℝ) (U : Config n) (z : ℂ) :
    (density β U).eval z = (gaugeDensity β U : ℂ) * bare (varied U z) := by
  letI : NeZero (slotCount n) := ⟨slots_ne n⟩
  simp only [density,eval_mul,eval_C,pf_value _ _ (double_count n),bare,varied,ordered_line]

theorem nodes (n : ℕ) [NeZero n] (β : ℝ) (k : ℕ) :
    Integrable (fun U => (density β U).eval (k:ℂ)) (linkMeasure n) := by
  have h := LatticeDag.Compact.good_integrable β (k:ℝ) (good_one n)
  simpa only [density_value,← Complex.ofReal_natCast,bare_real,Pi.one_apply,berezin_one] using h

#print axioms SeaDisk.density
#print axioms SeaDisk.density_degree
#print axioms SeaDisk.density_value
#print axioms SeaDisk.nodes

end SeaDisk
end
