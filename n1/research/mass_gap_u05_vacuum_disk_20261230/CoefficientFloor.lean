import SeaDisk.Modes
import SeaDisk.PressureFloor
import SeaDisk.Jets

/-! The Wilson stencil forces growth from each mass coefficient to the coefficient two orders later, throughout the initial volume window. -/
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

theorem resolve_coeff (he : Even n) (h : gaugeDensity β U ≠ 0) {F : Slot n → ℂ[X]}
    (g : ∀ i, Indicator (eigenSquare U i) (density β U) (F i)) (j : ℕ) :
    ∑ i, ((F i).coeff j).re = 2 * (j:ℝ) * ((density β U).coeff j).re := by
  rw [← Complex.re_sum,← finset_sum_coeff,resolve_modes he h g,coeff_C_mul,euler_coeff]
  norm_num [Complex.mul_re]
  ring

def capacity (n : ℕ) := (12/199:ℝ)*(n:ℝ)^4

theorem density_step (hn : EvenBox n) (β : ℝ) (U : Config n) (j : ℕ) :
    (capacity n - j) * ((density β U).coeff j).re ≤
      ((j:ℝ)+2) * ((density β U).coeff (j+2)).re := by
  by_cases h : gaugeDensity β U = 0
  · have g : density β U = 0 := by
      apply Polynomial.funext
      intro z
      simp [density_value,h]
    simp [g]
  have he := box_even hn
  obtain ⟨F,g⟩ := indicators he h
  have v := sum_le_sum (s:=univ) (fun i _ => (g i).step (eigen_window h i) j)
  rw [← sum_mul,deficit_sum h,sum_add_distrib,resolve_coeff he h g,
    resolve_coeff he h g] at v
  have t := mul_le_mul_of_nonneg_right (complement_floor hn h)
    (Complex.nonneg_iff.mp (density_bright he β U j)).1
  change uvScale n * _ ≤ _ at t
  rw [uv_scale] at t
  unfold capacity
  push_cast at v
  linarith only [v,t]

#print axioms SeaDisk.resolve_coeff
#print axioms SeaDisk.capacity
#print axioms SeaDisk.density_step

end SeaDisk
end
