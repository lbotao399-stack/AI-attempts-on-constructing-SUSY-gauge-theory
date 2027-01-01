import SeaDisk.ProductSlope
import BoundaryWords.Resolution
import BoundaryWords.Pressure

/-! Identify the actual pressure insertion with twice the Euler derivative of the mass polynomial. -/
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
open scoped ComplexOrder
variable {x : ℝ}
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial

theorem fourth_slope (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    (m:ℂ)*(derivative (fourthLine β U)).eval (m:ℂ) =
      2 * (massReading m U:ℂ) * (fourthLine β U).eval (m:ℂ) := by
  have g := product_slope (fun i => massQuad (eigenSquare U i))
    (fun i => (BoundaryWords.occupied m (eigenSquare U i):ℂ))
    (fun i => quad_slope p (eigen_window h i))
  rw [mass_spectrum h p b,Complex.ofReal_sum,fourthLine,← map_pow,derivative_mul,
    derivative_C,zero_mul,zero_add,eval_mul,eval_mul,mul_left_comm,g]
  ring

theorem fourth_cancel (P : ℂ[X]) {J : ℂ} (e : P.eval z ≠ 0)
    (g : z * (derivative (P^4)).eval z = 2*J*(P^4).eval z) :
    2*z*(derivative P).eval z = P.eval z * J := by
  rw [derivative_pow,eval_mul,eval_mul,eval_pow,eval_pow] at g
  norm_num at g
  apply mul_left_cancel₀ (pow_ne_zero 3 e)
  linear_combination g/2

theorem pressure_point (he : Even n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) (U : Config n) :
    2 * (m:ℂ) * (derivative (density β U)).eval (m:ℂ) = (pressureDensity β m U:ℂ) := by
  by_cases h : gaugeDensity β U = 0
  · have e : density β U = 0 := by
      apply Polynomial.funext
      intro z
      simp [density_value,h]
    simp [e,pressureDensity,seaDensity,h]
  have u : vacuum U m ≠ 0 :=
    vacuum_massive_nonzero β U h m p b (by rw [charge_orientation he]; norm_num)
  have a : (density β U).eval (m:ℂ) = (seaDensity β m U:ℂ) := by
    rw [density_value,bare_real,← sea_val he p b]
  have e : (density β U).eval (m:ℂ) ≠ 0 := by
    rw [a]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero h (norm_ne_zero_iff.mpr u))
  rw [pressureDensity,Complex.ofReal_mul,← a]
  apply fourth_cancel _ e
  rw [density_fourth he h]
  exact fourth_slope h p b

#print axioms SeaDisk.fourth_slope
#print axioms SeaDisk.fourth_cancel
#print axioms SeaDisk.pressure_point

end SeaDisk
end
