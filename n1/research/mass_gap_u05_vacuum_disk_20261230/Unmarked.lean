import SeaDisk.PhysicalCoefficients

/-! The exact normalized physical sea polynomial and its crossed-contact moments at zero mass. -/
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
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

def relative (n : ℕ) [NeZero n] (β : ℝ) : ℂ[X] :=
  C ((denominator (n:=n) β 0)⁻¹) * sea n β

def globalMoment (n : ℕ) [NeZero n] (β : ℝ) (k : ℕ) :=
  LatticeGap.expect β 0 (fun _ => contracted n k)

theorem relative_bright (h : Even n) (β : ℝ) : Bright (relative n β) := by
  apply Bright.mul _ (sea_bright h β)
  apply bright_C
  rw [axis_norm (sea_constant h β),← Complex.ofReal_inv]
  exact pos_real (inv_nonneg.mpr (norm_nonneg _))

theorem relative_bound_degree (n : ℕ) [NeZero n] (β : ℝ) :
    (relative n β).natDegree ≤ pairCount n :=
  (natDegree_C_mul_le _ _).trans (sea_degree _ _)

theorem relative_value (n : ℕ) [NeZero n] (β : ℝ) (z : ℂ) :
    (relative n β).eval z = (sea n β).eval z / denominator (n:=n) β 0 := by
  rw [relative,eval_mul,eval_C,inv_mul_eq_div]

theorem relative_real (n : ℕ) [NeZero n] (β t : ℝ) :
    ‖(relative n β).eval (t:ℂ)‖ =
      ‖denominator (n:=n) β t‖ / ‖denominator (n:=n) β 0‖ := by
  rw [relative_value,sea_real,norm_div]

theorem global_jet (n : ℕ) [NeZero n] (β : ℝ) (k : ℕ) :
    jetAt (relative n β) k = globalMoment n β k := by
  rw [relative,jetAt,coeff_C_mul,mul_assoc,← jetAt,sea_order,inv_mul_eq_div]
  rfl

theorem global_moment_positive (h : Even n) (β : ℝ) (k : ℕ) : 0 ≤ globalMoment n β k := by
  rw [← global_jet,jetAt]
  exact mul_nonneg (relative_bright h β k) (Nat.cast_nonneg _)

#print axioms SeaDisk.relative
#print axioms SeaDisk.globalMoment
#print axioms SeaDisk.relative_bright
#print axioms SeaDisk.relative_bound_degree
#print axioms SeaDisk.relative_value
#print axioms SeaDisk.relative_real
#print axioms SeaDisk.global_jet
#print axioms SeaDisk.global_moment_positive

end SeaDisk
end
