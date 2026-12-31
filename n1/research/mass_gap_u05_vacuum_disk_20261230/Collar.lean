import SeaDisk.FullSupport
import XuGap.ActualU2OriginalDenominator

/-! At fixed geometry the support of the gauge ensemble and of each nonnegative global Taylor coefficient is independent of the coupling. -/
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
open XuGap.ActualU2FlatInvertibility XuGap.ActualU2EndpointBridge

theorem every_denominator (hn : Even n) (β : ℝ) : denominator (n:=n) β 0 ≠ 0 := by
  have l : 2 ≤ n := by obtain ⟨r,q⟩ := hn; have := NeZero.pos n; omega
  let g : Geometry := ⟨n,l,hn⟩
  have p : 0 < (denominator (n:=n) β 0).re :=
    original_massless_denominator_positive_of_flat_overlap_unit g β (flat_overlap_unit g β)
  intro e
  rw [e,Complex.zero_re] at p
  exact lt_irrefl _ p

theorem active_iff (U : Config n) (β t : ℝ) :
    gaugeDensity β U ≠ 0 ↔ gaugeDensity t U ≠ 0 := by
  have e : ∀ x μ ν,
      (if μ < ν then plaquetteWeight β (plaquette U x μ ν) else 1) ≠ 0 ↔
      (if μ < ν then plaquetteWeight t (plaquette U x μ ν) else 1) ≠ 0 := by
    intro x μ ν
    split <;> simp [plaquetteWeight,Real.exp_ne_zero]
  simp only [gaugeDensity,Finset.prod_ne_zero_iff,e]

theorem order_support (he : Even n) (β : ℝ) (j : ℕ) :
    globalMoment n β j ≠ 0 ↔ ∃ U : Config n, globalWeight β U j ≠ 0 := by
  simp only [ne_eq,order_zero he (every_denominator he β),not_forall]

theorem order_transfer (he : Even n) (β t : ℝ) (j : ℕ) :
    globalMoment n β j ≠ 0 ↔ globalMoment n t j ≠ 0 := by
  rw [order_support he,order_support he]
  apply exists_congr
  intro U
  rw [globalWeight,globalWeight,mul_ne_zero_iff,mul_ne_zero_iff,
    Complex.ofReal_ne_zero,Complex.ofReal_ne_zero,active_iff U β t]

#print axioms SeaDisk.every_denominator
#print axioms SeaDisk.active_iff
#print axioms SeaDisk.order_support
#print axioms SeaDisk.order_transfer

end SeaDisk
end
