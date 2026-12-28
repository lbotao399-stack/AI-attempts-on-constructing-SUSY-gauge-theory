import FixedMonotone

/-! # A measurable majorant can be replaced by the exact Euclidean scalar -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}

omit [CompleteSpace H] in
theorem fixed_test_scalar (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S R)
    (h : fixedTest S Ω R n) : fixedScalar S Ω R n := by
  obtain ⟨G,hg',k⟩ := h
  let F := fun t s => limUnder atTop (fixedReading S Ω R t s)
  have one : ∀ᶠ t in atTop,
      (IntegrableOn (fun s => s^n * F t s) (Ioc 0 1) volume ∧
        ∀ s ∈ Ioc (0:ℝ) 1, Tendsto (fixedReading S Ω R t s) atTop (𝓝 (F t s))) ∧
      (∫ s in Ioc (0:ℝ) 1, s^n * F t s) ∈ Icc 0 (∫ s in Ioc (0:ℝ) 1, s^n * G t s) := by
    filter_upwards [hg',eventually_ge_atTop 0] with t ht ht'
    have lim (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :=
      fixed_reading_limit hg hc ht' (ht.2 s hs)
    have meas : AEStronglyMeasurable (F t) (volume.restrict (Ioc 0 1)) := by
      refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℝ)
        (f := fun K s => fixedReading S Ω R t (max 0 s) K)
        (fun K => (fixed_antitone S Ω R t K).measurable.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [max_eq_right hs.1.le]
      exact (lim s hs).1
    have b (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
        s^n * F t s ∈ Icc 0 (s^n * G t s) :=
      ⟨mul_nonneg (pow_nonneg hs.1.le _) (lim s hs).2.1,
        mul_le_mul_of_nonneg_left (lim s hs).2.2 (pow_nonneg hs.1.le _)⟩
    have hf : IntegrableOn (fun s => s^n * F t s) (Ioc 0 1) volume := by
      refine ht.1.mono' (((measurable_id.pow_const n).aestronglyMeasurable).mul meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (b s hs).1]
      exact (b s hs).2
    refine ⟨⟨hf,fun s hs => (lim s hs).1⟩,
      setIntegral_nonneg measurableSet_Ioc (fun s hs => (b s hs).1),
      setIntegral_mono_on hf ht.1 measurableSet_Ioc (fun s hs => (b s hs).2)⟩
  exact ⟨F,one.mono (fun _ a => a.1),tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds k (one.mono fun _ a => a.2.1) (one.mono fun _ a => a.2.2)⟩

#print axioms XuGap.EnergyUnits.fixed_test_scalar

end EnergyUnits
end XuGap
