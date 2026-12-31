import SeaDisk.OrderedCoefficients

/-! Mass coefficients are contact-ordered moments before and after gauge averaging. The identity includes all orders and every rank. -/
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
variable {n : ℕ} [NeZero n] {i j : Slot n} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory
open scoped ComplexOrder

theorem marked_density (β : ℝ) (U : Config n) :
    density β U = C (gaugeDensity β U : ℂ) * marked U 1 := by
  refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_
    ((Set.Ioo_infinite (zero_lt_one : (0:ℝ)<1)).image Complex.ofReal_injective.injOn))
  rintro z ⟨t,h,rfl⟩
  have e : 1-(t:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr h.2).ne'
  exact (density_value β U _).trans (by rw [eval_mul,eval_C,marked_bare U e])

def globalWeight (β : ℝ) (U : Config n) (k : ℕ) :=
  (gaugeDensity β U:ℂ) * berezin U 0 (contracted n k)

theorem density_order (β : ℝ) (U : Config n) (k : ℕ) :
    jetAt (density β U) k = globalWeight β U k := by
  rw [marked_density,jetAt,coeff_C_mul,mul_assoc,← jetAt,marked_value,orderedValue,
    one_mul]
  rfl

theorem global_pos (hn : Even n) (β : ℝ) (U : Config n) (k : ℕ) :
    0 ≤ globalWeight β U k := by
  rw [← density_order,jetAt]
  exact mul_nonneg (density_bright hn β U k) (Nat.cast_nonneg _)

theorem sea_order (n : ℕ) [NeZero n] (β : ℝ) (k : ℕ) :
    jetAt (sea n β) k = ∫ U : Config n, globalWeight β U k ∂linkMeasure n := by
  simp only [jetAt,sea,coefficient_integral (density_degree β) (nodes n β),
    ← density_order,integral_mul_const]

#print axioms SeaDisk.marked_density
#print axioms SeaDisk.globalWeight
#print axioms SeaDisk.density_order
#print axioms SeaDisk.global_pos
#print axioms SeaDisk.sea_order

end SeaDisk
end
