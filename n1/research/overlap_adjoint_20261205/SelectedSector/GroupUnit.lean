import SelectedSector.GroupContinuity

/-! One sequence of normalized Haar averages, chosen before taking
the Gram fibers. Convergence is strong on every original vector. -/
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



theorem groupMean_close (hk : K ∈ 𝓝 (1:L)) (v : H) {ε : ℝ}
    (he : ∀ x ∈ K, ‖P.W x v - v‖ ≤ ε) : ‖groupMean P hc v - v‖ ≤ ε := by
  have ht : IntegrableOn (fun x => P.W x v) K haar :=
    (P.strong v).continuousOn.integrableOn_compact hc
  have hm := groupMean_pos hk hc
  have hi := norm_setIntegral_le_of_norm_le_const (μ:=(haar : Measure L))
    (f:=fun x => P.W x v - v) hc.measure_lt_top he
  rw [integral_sub ht (integrableOn_const.mpr (Or.inr hc.measure_lt_top) : IntegrableOn (fun _ => v) K haar),setIntegral_const] at hi
  have hu : groupMean P hc v - v =
      ((haar : Measure L).real K)⁻¹ • ((∫ x in K, P.W x v ∂haar) - (haar : Measure L).real K • v) := by
    rw [smul_sub,inv_smul_smul₀ hm.ne']
    rfl
  rw [hu,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hm).le]
  exact (mul_le_mul_of_nonneg_left hi (inv_pos.mpr hm).le).trans_eq (by
    rw [mul_comm ε,← mul_assoc,inv_mul_cancel₀ hm.ne',one_mul])

theorem groupMean_comm (X : H →L[ℂ] H) (h : ∀ g, Commute X (P.W g : H →L[ℂ] H)) :
    Commute X (groupMean P hc) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.mul_apply,groupMean,ContinuousLinearMap.smul_apply,
    ← Complex.coe_smul,map_smul]
  exact congrArg (fun Y : H →L[ℂ] H => ((((haar : Measure L).real K)⁻¹ : ℝ) : ℂ) • Y v)
    (groupSum_comm P hc X h).eq

variable [SecondCountableTopology L]

theorem compact_sequence (L : Type) [Group L] [TopologicalSpace L]
    [LocallyCompactSpace L] [SecondCountableTopology L] :
    ∃ K : ℕ → Set L, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ∈ 𝓝 (1:L)) ∧
      ∀ V ∈ 𝓝 (1:L), ∀ᶠ n in atTop, K n ⊆ V := by
  obtain ⟨U,hU⟩ := (𝓝 (1:L)).exists_antitone_basis
  choose K hc hx hs using fun n => exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (hU.mem n))
  exact ⟨K,hc,fun n => mem_interior_iff_mem_nhds.mp (hx n),fun V hv =>
    (hU.eventually_subset hv).mono fun n hn => (hs n).trans (interior_subset.trans hn)⟩

theorem groupMean_sequence :
    ∃ A : ℕ → H →L[ℂ] H, (∀ n, ‖A n‖ ≤ 1) ∧
      (∀ v, Tendsto (fun n => A n v) atTop (𝓝 v)) ∧
      (∀ n, Continuous (fun g => (P.W g : H →L[ℂ] H) * A n)) ∧
      (∀ n (v : H), (∀ g, P.W g v = v) → A n v = v) ∧
      ∀ n (X : H →L[ℂ] H), (∀ g, Commute X (P.W g : H →L[ℂ] H)) → Commute X (A n) := by
  obtain ⟨K,hc,hk,hs⟩ := compact_sequence L
  refine ⟨fun n => groupMean P (hc n),fun n => groupMean_norm P (hc n),?_,
    fun n => groupMean_continuous P (hc n),fun n v => groupMean_fixed P (hc n) (hk n),
    fun n => groupMean_comm P (hc n)⟩
  intro v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp := (P.strong v).tendsto 1
  rw [P.one] at hp
  filter_upwards [hs _ (Metric.tendsto_nhds.mp hp (ε/2) (half_pos hε))] with n hn
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  exact groupMean_close P (hc n) (hk n) v (fun x hx => by simpa only [dist_eq_norm] using (show dist (P.W x v) v < ε/2 from hn hx).le)

#print axioms XuGap.SelectedSector.groupMean_close
#print axioms XuGap.SelectedSector.groupMean_comm
#print axioms XuGap.SelectedSector.compact_sequence
#print axioms XuGap.SelectedSector.groupMean_sequence
end XuGap.SelectedSector
