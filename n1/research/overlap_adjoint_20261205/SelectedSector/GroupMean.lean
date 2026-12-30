import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import XuGap.ActualOriginalPoincareFiber

/-! Haar integration of a strongly continuous unitary action on
a compact set. All operator bounds use the original Hilbert norm. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open MeasureTheory.Measure
open scoped symmDiff
variable {L : Type} [Group L] [TopologicalSpace L] [MeasurableSpace L]
    [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L] [T2Space L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (P : ActualOriginalPoincareFiber (L:=L) S)
    {K : Set L} (hc : IsCompact K)


def groupSumLinear : H →ₗ[ℂ] H where
  toFun v := ∫ x in K, P.W x v ∂haar
  map_add' v w := by
    simp only [map_add]
    exact integral_add ((P.strong v).continuousOn.integrableOn_compact hc)
      ((P.strong w).continuousOn.integrableOn_compact hc)
  map_smul' z v := by
    simp only [map_smul,RingHom.id_apply]
    exact integral_smul z _

omit [CompleteSpace H] in
theorem groupSum_bound (v : H) :
    ‖groupSumLinear P hc v‖ ≤ (haar : Measure L).real K * ‖v‖ := by
  rw [mul_comm]
  exact norm_setIntegral_le_of_norm_le_const hc.measure_lt_top
    (fun x _ => (P.W x).norm_map v |>.le)

def groupSum : H →L[ℂ] H := (groupSumLinear P hc).mkContinuous _
  (groupSum_bound P hc)

omit [CompleteSpace H] in
theorem groupSum_norm : ‖groupSum P hc‖ ≤ (haar : Measure L).real K :=
  LinearMap.mkContinuous_norm_le _ measureReal_nonneg _

omit [CompleteSpace H] in
theorem groupSum_apply (v : H) :
    groupSum P hc v = ∫ x in K, P.W x v ∂haar := rfl

theorem groupSum_fixed {v : H} (h : ∀ g, P.W g v = v) :
    groupSum P hc v = (haar : Measure L).real K • v := by
  simp only [groupSum_apply,h,setIntegral_const]

theorem groupSum_comm (X : H →L[ℂ] H) (h : ∀ g, Commute X (P.W g : H →L[ℂ] H)) :
    Commute X (groupSum P hc) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,groupSum_apply,groupSum_apply,
    ← X.integral_comp_comm ((P.strong v).continuousOn.integrableOn_compact hc)]
  exact integral_congr_ae (Eventually.of_forall fun g =>
    congrArg (fun Y : H →L[ℂ] H => Y v) (h g).eq)

def groupMean (P : ActualOriginalPoincareFiber (L:=L) S) {K : Set L} (hc : IsCompact K) :
    H →L[ℂ] H := ((haar : Measure L).real K)⁻¹ • groupSum P hc

omit [CompleteSpace H] in
theorem groupMean_norm : ‖groupMean P hc‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [groupMean,ContinuousLinearMap.smul_apply,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg),one_mul]
  apply (mul_le_mul_of_nonneg_left (groupSum_bound P hc v) (inv_nonneg.mpr measureReal_nonneg)).trans
  by_cases h : (haar : Measure L).real K = 0
  · simp [h]
  rw [← mul_assoc,inv_mul_cancel₀ h,one_mul]

omit [T2Space L] in
theorem groupMean_pos (hk : K ∈ 𝓝 (1:L)) (hc : IsCompact K) :
    0 < (haar : Measure L).real K :=
  ENNReal.toReal_pos (measure_pos_of_mem_nhds _ hk).ne' hc.measure_lt_top.ne

theorem groupMean_fixed (hk : K ∈ 𝓝 (1:L)) {v : H} (h : ∀ g, P.W g v = v) :
    groupMean P hc v = v := by
  rw [groupMean,ContinuousLinearMap.smul_apply,groupSum_fixed P hc h,inv_smul_smul₀
    (groupMean_pos hk hc).ne']

#print axioms XuGap.SelectedSector.groupSumLinear
#print axioms XuGap.SelectedSector.groupSum_bound
#print axioms XuGap.SelectedSector.groupSum
#print axioms XuGap.SelectedSector.groupSum_norm
#print axioms XuGap.SelectedSector.groupSum_apply
#print axioms XuGap.SelectedSector.groupSum_fixed
#print axioms XuGap.SelectedSector.groupSum_comm
#print axioms XuGap.SelectedSector.groupMean
#print axioms XuGap.SelectedSector.groupMean_norm
#print axioms XuGap.SelectedSector.groupMean_pos
#print axioms XuGap.SelectedSector.groupMean_fixed
end XuGap.SelectedSector
