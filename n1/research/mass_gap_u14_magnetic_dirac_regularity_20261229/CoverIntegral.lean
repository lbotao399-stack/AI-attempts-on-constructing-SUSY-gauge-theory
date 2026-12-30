import Regularity.Cover

/-!
# Control of the outer annulus by the mass in the original cell
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


variable {u : Vec → Fiber}

theorem measurable_cell : MeasurableSet unitCell :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem Test.portion_cell (p : Test u) : Integrable (portion unitCell u) volume := by
  have h : IntegrableOn (density u) unitCell volume :=
    (p.smooth.continuous.norm.pow 2).integrableOn_Icc.mono_set
      (fun _ hx => in_box hx)
  exact h.integrable_indicator measurable_cell

theorem Test.portion_outer (p : Test u) : Integrable (portion coverBall u) volume := by
  have h : IntegrableOn (density u) coverBall volume :=
    (p.smooth.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact h.integrable_indicator Metric.isClosed_closedBall.measurableSet

theorem Test.portion_disk (p : Test u) {a : Vec} {z : ℝ} (b : a ∈ box) (m : z ≤ 1) :
    Integrable (portion (disk a z) u) volume := by
  have h : IntegrableOn (density u) coverBall volume :=
    (p.smooth.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact (h.mono_set (disk_subset b m)).integrable_indicator (disk_measurable a z)

def fullMass (u : Vec → Fiber) := ∫ x, portion unitCell u x

def localMass (a : Vec) (z : ℝ) (u : Vec → Fiber) := ∫ x, portion (disk a z) u x

theorem Test.outer_mass (p : Test u) :
    (∫ x, portion coverBall u x) ≤ (translates.card:ℝ)*fullMass u := by
  have h (k : Shift) (_ : k ∈ translates) :
      Integrable (fun x => portion unitCell u (shiftVec k x)) volume :=
    p.portion_cell.comp_add_right (fun i => (k i:ℝ))
  refine (integral_mono p.portion_outer (integrable_finset_sum _ h) (cover_sum p)).trans_eq ?_
  rw [integral_finset_sum _ h]
  have t (k : Shift) : (∫ x, portion unitCell u (shiftVec k x)) = fullMass u :=
    integral_add_right_eq_self _ (fun i => (k i:ℝ))
  simp only [t,sum_const,nsmul_eq_mul]

theorem fullMass_eq (u : Vec → Fiber) :
    fullMass u = ∫ x, ‖u x‖^2 ∂unitMeasure := by
  rw [fullMass,portion,integral_indicator measurable_cell]
  rfl

#print axioms XuGap.MagneticGrid.Regularity.measurable_cell
#print axioms XuGap.MagneticGrid.Regularity.Test.portion_cell
#print axioms XuGap.MagneticGrid.Regularity.Test.portion_outer
#print axioms XuGap.MagneticGrid.Regularity.Test.portion_disk
#print axioms XuGap.MagneticGrid.Regularity.fullMass
#print axioms XuGap.MagneticGrid.Regularity.localMass
#print axioms XuGap.MagneticGrid.Regularity.Test.outer_mass
#print axioms XuGap.MagneticGrid.Regularity.fullMass_eq

end XuGap.MagneticGrid.Regularity
