import SeaMeasured.Far
import SeaMeasured.Paths
import SeaMeasured.Original

/-! A squared counting budget of order one mesh gives an integrated energy of order one mesh. -/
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
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {κ : Type*} (o : ι → κ) (near : ι → ι → Prop)
variable {A B J M N : ℝ}
variable {τ K w C P : ℝ}
def pathPrice (r : FixedRegulator) (M J K P C : ℝ) :=
  M * (J * unitPrice r K) + 2 * P * C

include law in
theorem path_energy (g : Geometry I o near M N)
    (d : Tests r μ U I F o near (probe r τ) J
      (C * r.spacing ^ 8 * SeaZero.volume r (probe r τ)))
    (hz : ∀ i ∈ I, 0 ≤ z i) (q : (∑ i ∈ I, z i ^ 2) ≤ r.spacing)
    (hu : probeMass r τ ≤ 1) (hb : Budget r (probeMass r τ) (costAt K w τ))
    (hK : 0 ≤ K) (hw : w ≤ Real.exp (-2*τ)) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hj : 0 ≤ J) (hc : 0 ≤ C) (hs : N * r.spacing ^ 4 ≤ P)
    (h : r.spacing ^ 2 * Real.exp τ ≤ 1) :
    Integrable (SeaChiral.cost r U (probe r τ) (cluster r I F z)) μ ∧
    (∫ w, SeaChiral.cost r U (probe r τ) (cluster r I F z) w ∂μ) ≤
      r.spacing * pathPrice r M J K P C * SeaZero.volume r (probe r τ) := by
  obtain ⟨ht,u⟩ := probe_between r τ
  have hv := normalizer r ht (u.le.trans hu)
  have hp := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cap_at_probe r hu hb hK hw) hj) hm
  have hf := far_bill r hc hv.le hn hs h
  have ha := r.spacing_pos
  refine ⟨finite_cluster r μ U I F z d.integrable,?_⟩
  apply (paths r μ U I F z law o near g d ht u hu hz hj (by positivity)).trans
  have w' := add_le_add hp hf
  have hp' := (mul_nonneg hn (pow_nonneg ha.le 4)).trans hs
  have k := unitPrice_nn r hK
  apply (mul_le_mul_of_nonneg_left w' (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right q (by positivity)).trans
  exact le_of_eq (by unfold pathPrice;ring)

#print axioms XuGap.SeaMeasured.pathPrice
#print axioms XuGap.SeaMeasured.path_energy

end XuGap.SeaMeasured
