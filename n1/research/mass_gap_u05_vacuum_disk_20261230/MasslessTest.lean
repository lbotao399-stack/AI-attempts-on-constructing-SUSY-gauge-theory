import SeaDisk.ZeroOrder
import SeaDisk.SignedShare

/-! Identify exactly the stratum that can contribute to the first derivative, including the link-integral null-set criterion. -/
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

theorem one_support (he : Even n) (β : ℝ) (U : Config n) :
    globalWeight β U 1 ≠ 0 ↔ gaugeDensity β U ≠ 0 ∧ nullCount U = 2 := by
  constructor
  · intro u
    obtain ⟨h,k,t⟩ := selection he u
    exact ⟨h,by omega⟩
  · rintro ⟨h,t⟩
    exact first_active he h (by omega)

theorem one_vanishes (he : Even n) (β : ℝ) (U : Config n) :
    globalWeight β U 1 = 0 ↔ (gaugeDensity β U ≠ 0 → nullCount U ≠ 2) := by
  have t := not_congr (one_support he β U)
  simpa only [ne_eq,not_not,not_and] using t

theorem order_ae (he : Even n) {β : ℝ} (e : denominator (n:=n) β 0 ≠ 0) (j : ℕ) :
    globalMoment n β j = 0 ↔ ∀ᵐ U : Config n ∂linkMeasure n, globalWeight β U j = 0 := by
  have a : Integrable (fun U : Config n => ‖globalWeight β U j‖) (linkMeasure n) :=
    (LatticeDag.Compact.good_integrable β 0 (good_const (contracted n j))).norm
  rw [← global_jet,relative,jetAt,coeff_C_mul,mul_assoc,← jetAt,mul_eq_zero,
    or_iff_right (inv_ne_zero e),← norm_eq_zero,absolute_order he,
    integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) a]
  simp only [Filter.EventuallyEq,Pi.zero_apply,norm_eq_zero]

#print axioms SeaDisk.one_support
#print axioms SeaDisk.one_vanishes
#print axioms SeaDisk.order_ae

end SeaDisk
end
