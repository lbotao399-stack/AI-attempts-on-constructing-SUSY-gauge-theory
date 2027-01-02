import SelectedSector.GroupMean

/-! The norm obstruction from the unsmeared group representation
is removed by an explicit symmetric-difference estimate. -/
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



def shiftedSet (g : L) (K : Set L) : Set L := (fun x => g⁻¹ * x) ⁻¹' K

omit [MeasurableSpace L] [BorelSpace L] [LocallyCompactSpace L] [T2Space L] in
theorem shiftedSet_compact (g : L) (hc : IsCompact K) : IsCompact (shiftedSet g K) := by
  have he : shiftedSet g K = (fun x => g * x) '' K := by
    ext x
    exact ⟨fun h => ⟨g⁻¹*x,h,mul_inv_cancel_left _ _⟩,by
      rintro ⟨x,hx,rfl⟩
      change g⁻¹ * (g*x) ∈ K
      simpa using hx⟩
  rw [he]
  exact hc.image (continuous_const.mul continuous_id)

theorem groupSum_shift (g : L) :
    (P.W g : H →L[ℂ] H) * groupSum P hc = groupSum P (shiftedSet_compact g hc) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.mul_apply,groupSum_apply,groupSum_apply,
    ← ContinuousLinearMap.integral_comp_comm _ ((P.strong v).continuousOn.integrableOn_compact hc)]
  have he := setIntegral_map_equiv (μ:=(haar : Measure L)) (MeasurableEquiv.mulLeft g)
    (fun x => P.W x v) (shiftedSet g K)
  have hh : (MeasurableEquiv.mulLeft g) ⁻¹' shiftedSet g K = K := by
    ext x
    change g⁻¹ * (g*x) ∈ K ↔ x ∈ K
    simp
  rw [hh,show (haar : Measure L).map (MeasurableEquiv.mulLeft g) = haar from
    map_mul_left_eq_self _ g] at he
  rw [he]
  exact integral_congr_ae (Eventually.of_forall fun x => (P.prod g x v).symm)

omit [CompleteSpace H] in
theorem groupSum_difference {T : Set L} (ht : IsCompact T) :
    ‖groupSum P hc - groupSum P ht‖ ≤ (haar : Measure L).real (K ∆ T) := by
  apply ContinuousLinearMap.opNorm_le_bound _ measureReal_nonneg
  intro v
  let f := fun x => P.W x v
  have hk : IntegrableOn f K haar := (P.strong v).continuousOn.integrableOn_compact hc
  have hu : IntegrableOn f T haar := (P.strong v).continuousOn.integrableOn_compact ht
  have hkt : (haar : Measure L) (K \ T) < ⊤ :=
    lt_of_le_of_lt (measure_mono diff_subset) hc.measure_lt_top
  have htk : (haar : Measure L) (T \ K) < ⊤ :=
    lt_of_le_of_lt (measure_mono diff_subset) ht.measure_lt_top
  have hd : Disjoint (K \ T) (T \ K) := Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.1
  rw [ContinuousLinearMap.sub_apply,groupSum_apply,groupSum_apply,
    ← integral_inter_add_diff ht.measurableSet hk,← integral_inter_add_diff hc.measurableSet hu,
    inter_comm T K,add_sub_add_left_eq_sub,show K ∆ T = K \ T ∪ T \ K from symmDiff_def _ _,
    measureReal_union hd (ht.measurableSet.diff hc.measurableSet) hkt.ne htk.ne,mul_comm,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_setIntegral_le_of_norm_le_const hkt (fun x _ => (P.W x).norm_map v |>.le))
    (norm_setIntegral_le_of_norm_le_const htk (fun x _ => (P.W x).norm_map v |>.le)))

#print axioms XuGap.SelectedSector.shiftedSet
#print axioms XuGap.SelectedSector.shiftedSet_compact
#print axioms XuGap.SelectedSector.groupSum_shift
#print axioms XuGap.SelectedSector.groupSum_difference
end XuGap.SelectedSector
