import SeaDisk.PressureSlope
import SeaDisk.EulerIntegral
import SeaDisk.Occupation

/-! The spectral soft count is twice the mean Taylor occupation under the sea. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

def firstOrder (n : ℕ) [NeZero n] (β m : ℝ) :=
  ∑ j ∈ range (pairCount n+1), (j:ℝ) * weight n β m j

def meanOrder (n : ℕ) [NeZero n] (β m : ℝ) :=
  ∑ j ∈ range (pairCount n+1), (j:ℝ) * probAt n β m j

theorem first_pressure (hn : Even n) (β : ℝ) (p : 0 < m) (b : m ≤ 1) :
    (pressure n β m : ℂ) = 2 * (m:ℂ) * (derivative (sea n β)).eval (m:ℂ) := by
  rw [pressure,← integral_complex_ofReal,mul_assoc,sea,
    euler_integral (density_degree β) (nodes n β),← integral_const_mul]
  exact integral_congr_ae <| Eventually.of_forall fun U => by
    dsimp only
    rw [← mul_assoc,pressure_point hn p b]

theorem pressure_first (hn : Even n) (β : ℝ) (p : 0 < m) (b : m ≤ 1) :
    pressure n β m = 2 * firstOrder n β m := by
  apply Complex.ofReal_injective
  rw [first_pressure hn β p b,mul_assoc,euler_sum (sea_degree n β),Complex.ofReal_mul,
    Complex.ofReal_ofNat,firstOrder,Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [weight,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_mul,
    Complex.ofReal_pow,← axis_norm (sea_bright hn β j)]
  ring

theorem soft_mean (tr : Trajectory) (i N : ℕ) (p : 0 < m) (b : m ≤ 1) :
    softCount tr i N m = 2 * meanOrder (tr.size i N) (tr.β i N) m := by
  rw [softCount,pressure_first (tr.lattice i N).even _ p b,mul_div_assoc]
  simp only [firstOrder,meanOrder,probAt,← mul_div_assoc,← Finset.sum_div,partitionSize]

#print axioms SeaDisk.firstOrder
#print axioms SeaDisk.meanOrder
#print axioms SeaDisk.first_pressure
#print axioms SeaDisk.pressure_first
#print axioms SeaDisk.soft_mean

end SeaDisk
end
