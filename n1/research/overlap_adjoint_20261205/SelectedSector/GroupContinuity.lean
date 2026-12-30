import SelectedSector.GroupShift

/-! The smeared orbit is continuous in operator norm, even when the
original unitary orbit has only the strong continuity of the source. -/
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



theorem group_shift_measure (z : L) (hc : IsCompact K) :
    Tendsto (fun g => (haar : Measure L).real (shiftedSet g K ∆ shiftedSet z K))
      (𝓝 z) (𝓝 0) := by
  let f : L → C(L,L) := fun g => ⟨(fun x => g⁻¹ * x),continuous_const.mul continuous_id⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f
    (continuous_fst.inv.mul continuous_snd)
  have hm (g : L) : MeasurePreserving (f g) haar haar := measurePreserving_mul_left _ _
  have he := tendsto_measure_symmDiff_preimage_nhds_zero (hf.tendsto z)
    (Eventually.of_forall hm) (hm z) hc.measurableSet.nullMeasurableSet hc.measure_lt_top.ne
  simpa only [ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he

theorem groupSum_continuous :
    Continuous (fun g => (P.W g : H →L[ℂ] H) * groupSum P hc) := by
  refine continuous_iff_continuousAt.mpr fun z => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(group_shift_measure z hc).eventually (gt_mem_nhds hε)] with g hg
  rw [dist_eq_norm,groupSum_shift,groupSum_shift]
  exact (groupSum_difference P (shiftedSet_compact g hc) (shiftedSet_compact z hc)).trans_lt hg

theorem groupMean_continuous :
    Continuous (fun g => (P.W g : H →L[ℂ] H) * groupMean P hc) := by
  have he (g : L) : (P.W g : H →L[ℂ] H) * groupMean P hc =
      ((haar : Measure L).real K)⁻¹ • ((P.W g : H →L[ℂ] H) * groupSum P hc) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.mul_apply,groupMean,ContinuousLinearMap.smul_apply,← Complex.coe_smul, map_smul]
  simp_rw [he]
  exact (groupSum_continuous P hc).const_smul _

#print axioms XuGap.SelectedSector.group_shift_measure
#print axioms XuGap.SelectedSector.groupSum_continuous
#print axioms XuGap.SelectedSector.groupMean_continuous
end XuGap.SelectedSector
