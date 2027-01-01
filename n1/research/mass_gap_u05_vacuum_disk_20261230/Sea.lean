import SeaDisk.Averaging
import SeaDisk.Integrand

/-! The complex mass polynomial evaluates to the unmodified SU(2) link integral for every complex argument, with the physical denominator on the real line. -/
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

def sea (n : ℕ) [NeZero n] (β : ℝ) : ℂ[X] :=
  averaged (pairCount n) (linkMeasure n) (density β)

theorem sea_degree (n : ℕ) [NeZero n] (β : ℝ) :
    (sea n β).natDegree ≤ pairCount n := averaged_degree _ _ _

theorem sea_integrable (n : ℕ) [NeZero n] (β : ℝ) (z : ℂ) :
    Integrable (fun U => (gaugeDensity β U : ℂ) * bare (varied U z)) (linkMeasure n) := by
  simpa only [density_value] using complex_integrable (density_degree β) (nodes n β) z

theorem sea_value (n : ℕ) [NeZero n] (β : ℝ) (z : ℂ) :
    (sea n β).eval z = ∫ U, (gaugeDensity β U : ℂ) * bare (varied U z) ∂linkMeasure n := by
  simpa only [density_value] using complex_integral (density_degree β) (nodes n β) z

theorem sea_real (n : ℕ) [NeZero n] (β t : ℝ) :
    (sea n β).eval (t:ℂ) = denominator (n:=n) β t := by
  simp only [sea_value,bare_real,denominator]

theorem sea_zero (n : ℕ) [NeZero n] (β : ℝ) :
    (sea n β).eval 0 = denominator (n:=n) β 0 := by
  simpa only [Complex.ofReal_zero] using sea_real n β 0

#print axioms SeaDisk.sea
#print axioms SeaDisk.sea_degree
#print axioms SeaDisk.sea_integrable
#print axioms SeaDisk.sea_value
#print axioms SeaDisk.sea_real
#print axioms SeaDisk.sea_zero

end SeaDisk
end
