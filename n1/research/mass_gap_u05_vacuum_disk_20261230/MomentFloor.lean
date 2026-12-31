import SeaDisk.CoefficientFloor
import SeaDisk.GlobalBound
import SeaDisk.Collar

/-! Integrate the two-step inequality and convert it to the original globally ordered chiral moments. -/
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

theorem coeff_absolute (he : Even n) (β : ℝ) (j : ℕ) :
    ‖(sea n β).coeff j‖ =
      ∫ U : Config n, ((density β U).coeff j).re ∂linkMeasure n := by
  have g := integral_re (coefficient_integrable (density_degree β) (nodes n β) j)
  rw [← coefficient_integral (density_degree β) (nodes n β)] at g
  have e : ((sea n β).coeff j).re = ‖(sea n β).coeff j‖ := by
    conv_lhs => rw [axis_norm (sea_bright he β j),Complex.ofReal_re]
  exact e.symm.trans g.symm

theorem sea_step (hn : EvenBox n) (β : ℝ) (j : ℕ) :
    (capacity n - j) * ‖(sea n β).coeff j‖ ≤
      ((j:ℝ)+2) * ‖(sea n β).coeff (j+2)‖ := by
  have g := coefficient_integrable (density_degree β) (nodes n β)
  rw [coeff_absolute (box_even hn),coeff_absolute (box_even hn),← integral_const_mul,
    ← integral_const_mul]
  exact integral_mono ((g j).re.const_mul _) ((g (j+2)).re.const_mul _)
    fun U => density_step hn β U j

theorem moment_step (hn : EvenBox n) (β : ℝ) (j : ℕ) :
    ((j:ℝ)+1) * (capacity n - j) * (globalMoment n β j).re ≤
      (globalMoment n β (j+2)).re := by
  simp only [coeff_global (box_even hn),relative,coeff_C_mul,norm_mul,norm_inv,
    Nat.factorial_succ,Nat.cast_succ,Nat.cast_mul]
  have g := mul_le_mul_of_nonneg_left (sea_step hn β j)
    (show 0 ≤ ((j:ℝ)+1)*j.factorial * ‖denominator (n:=n) β 0‖⁻¹ by positivity)
  linarith only [g]

#print axioms SeaDisk.coeff_absolute
#print axioms SeaDisk.sea_step
#print axioms SeaDisk.moment_step

end SeaDisk
end
