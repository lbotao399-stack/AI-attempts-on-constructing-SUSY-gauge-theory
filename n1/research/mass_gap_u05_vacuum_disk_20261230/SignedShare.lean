import SeaDisk.Occupation
import SeaDisk.GlobalBound

/-! Express the occupation probabilities in terms of the actual massless globally ordered products. -/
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

theorem absolute_order (hn : Even n) (β : ℝ) (j : ℕ) :
    ‖jetAt (sea n β) j‖ = ∫ U : Config n, ‖globalWeight β U j‖ ∂linkMeasure n := by
  rw [sea_order]
  have e : (fun U : Config n => globalWeight β U j) = fun U => (‖globalWeight β U j‖:ℂ) :=
    funext fun U => axis_norm (global_pos hn β U j)
  conv_lhs => rw [e,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

theorem weight_identity (hn : Even n) (β m : ℝ) (j : ℕ) :
    weight n β m j =
      m^j / (j.factorial:ℝ) * ∫ U : Config n, ‖globalWeight β U j‖ ∂linkMeasure n := by
  rw [weight,← absolute_order hn,jetAt,norm_mul,Complex.norm_natCast]
  have e : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp
  ring

theorem order_identity (hn : Even n) (m : ℝ) (j : ℕ)
    (e : denominator (n:=n) β 0 ≠ 0) :
    probAt n β m j = probAt n β m 0 * (globalMoment n β j).re * m^j / (j.factorial:ℝ) := by
  rw [prob_zero,probAt,weight,coeff_global hn,relative,coeff_C_mul,norm_mul,norm_inv]
  have f : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have g := norm_ne_zero_iff.mpr e
  by_cases t : ‖denominator (n:=n) β m‖ = 0
  · simp [t]
  field_simp
  ring

#print axioms SeaDisk.absolute_order
#print axioms SeaDisk.weight_identity
#print axioms SeaDisk.order_identity

end SeaDisk
end
