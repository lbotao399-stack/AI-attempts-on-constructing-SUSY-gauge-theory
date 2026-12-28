import BareMatrix

/-!
# The unmodified collar is measurable and takes values in the unit interval
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)

theorem bump_unit (M : Mat2) : 0 ≤ cutoffBump M ∧ cutoffBump M ≤ 1 := by
  unfold cutoffBump
  split
  next h =>
    refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr ?_⟩
    simp only [inv_neg,neg_nonpos]
    exact inv_nonneg.mpr (sub_nonneg.mpr h.le)
  · norm_num

theorem collar_unit (M : Mat2) : 0 ≤ collar M ∧ collar M ≤ 1 := by
  refine ⟨integral_nonneg fun u => mul_nonneg (bump_unit _).1 (bump_unit _).1,?_⟩
  let q := fun v : SU2 => cutoffBump (fundamental v) * cutoffBump (star M * fundamental v)
  change ∫ v, q v ∂gaugeHaar ≤ 1
  by_cases h : Integrable q gaugeHaar
  · have e : ∀ u, q u ≤ 1 :=
      fun u => mul_le_one₀ (bump_unit _).2 (bump_unit _).1 (bump_unit _).2
    simpa using integral_mono h (integrable_const (1:ℝ)) e
  rw [integral_undef h]
  norm_num

theorem bump_meas {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {L : X → Mat2} (c : Continuous L) :
    Measurable (fun x => cutoffBump (L x)) := by
  have e : Measurable (fun x => (240:ℝ)^2*(2-traceReal (L x))) :=
    (continuous_const.mul (continuous_const.sub
      (Complex.continuous_re.comp c.matrix_trace))).measurable
  exact Measurable.ite (measurableSet_lt e measurable_const)
    ((measurable_const.sub e).inv.neg.exp) measurable_const

theorem collar_meas {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {L : X → Mat2} (c : Continuous L) :
    Measurable (fun x => collar (L x)) := by
  have a : Continuous (fun v : X × SU2 => fundamental v.2) := continuous_link.comp continuous_snd
  have b : Continuous (fun v : X × SU2 => star (L v.1) * fundamental v.2) :=
    (c.comp continuous_fst).star.matrix_mul a
  exact ((bump_meas a).mul (bump_meas b)).stronglyMeasurable.integral_prod_right.measurable

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.bump_unit
#print axioms XuGap.MagneticGrid.collar_unit
#print axioms XuGap.MagneticGrid.bump_meas
#print axioms XuGap.MagneticGrid.collar_meas
