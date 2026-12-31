import SeaMeasured.Gram

/-! Integration precedes all estimates on the mixed terms. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : ι → Ω → Row r.geometry.n) (z : ι → ℝ)
variable {f h : Ω → Row r.geometry.n} {t y : ℝ}
def entry (t : ℝ) (i j : ι) := ∫ w, gram r U t (F i) (F j) w ∂μ

def FiniteGram (t : ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, Integrable (gram r U t (F i) (F j)) μ

variable (int : FiniteGram r μ U I F t)

include int

theorem finite_diagonal (i : ι) (hi : i ∈ I) :
    Integrable (SeaChiral.cost r U t (F i)) μ := by
  rw [← gram_self]
  exact int i hi i hi

theorem finite_cluster :
    Integrable (SeaChiral.cost r U t (cluster r I F z)) μ := by
  rw [show SeaChiral.cost r U t (cluster r I F z) = _ from funext (quadratic r U I F z t)]
  exact integrable_finset_sum I fun i hi => integrable_finset_sum I fun j hj =>
    (int i hi j hj).const_mul _

theorem compute_cluster :
    (∫ w, SeaChiral.cost r U t (cluster r I F z) w ∂μ) =
      ∑ i ∈ I, ∑ j ∈ I, (z i * z j) * entry r μ U F t i j := by
  simp_rw [quadratic]
  rw [integral_finset_sum I (fun i hi => integrable_finset_sum I fun j hj =>
    (int i hi j hj).const_mul (z i * z j))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finset_sum I (fun j hj => (int i hi j hj).const_mul (z i * z j))]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

#print axioms XuGap.SeaMeasured.entry
#print axioms XuGap.SeaMeasured.FiniteGram
#print axioms XuGap.SeaMeasured.finite_diagonal
#print axioms XuGap.SeaMeasured.finite_cluster
#print axioms XuGap.SeaMeasured.compute_cluster

end XuGap.SeaMeasured
