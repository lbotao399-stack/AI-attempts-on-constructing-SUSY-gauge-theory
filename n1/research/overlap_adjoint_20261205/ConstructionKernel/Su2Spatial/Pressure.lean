import Su2Spatial.Volume

/-! The original positive-mass normalization pays a bounded cost per site.
No product decomposition of the interacting density is assumed. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem partition_floor (β m : ℝ) (hm : 0 < m) (ht : m ≤ 1) :
    ∃ q : ℝ, 0 < q ∧ ∀ r : FixedRegulator, r.beta = β →
      q ^ Fintype.card (Site r.geometry.n) ≤ massZ r m := by
  obtain ⟨c,D,hc,hc',ho,hd,hD⟩ := weight_floor β
  letI := gauge_full
  have hg : 0 < gaugeHaar.real D :=
    ENNReal.toReal_pos (ho.measure_pos _ ⟨1,hd⟩).ne' (measure_lt_top _ _).ne
  refine ⟨gaugeHaar.real D^4 * (c^16*m^6),by positivity,?_⟩
  intro r hr
  letI := links_probability r.geometry.n
  let A := Set.univ.pi (fun _ : Link r.geometry.n => D)
  have hA : MeasurableSet A :=
    MeasurableSet.pi (Set.countable_univ) (fun _ _ => ho.measurableSet)
  rw [massZ_eq,mul_pow,← product_mass]
  apply le_trans _ (setIntegral_le_integral (s:=A) (mass_integrable r m)
    (Eventually.of_forall (nonnegative_mass_weight r m hm)))
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (integrable_const _).integrableOn (mass_integrable r m).integrableOn hA
  intro U hU
  have h : (c^16)^Fintype.card (Site r.geometry.n) ≤ gaugeDensity r.beta U := by
    rw [hr]
    exact gauge_floor β c D hc hc' hD U (fun i => hU i (Set.mem_univ i))
  have hg' := lt_of_lt_of_le (by positivity : 0 < (c^16)^Fintype.card (Site r.geometry.n)) h
  rw [massWeight,mul_pow]
  refine mul_le_mul h ?_ (by positivity) hg'.le
  rw [← pow_mul,sites_count]
  exact (vacuum_bounds r.beta U m r.geometry.even hg'.ne' hm ht).1

theorem pressure_bound (β m : ℝ) (hm : 0 < m) (ht : m ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : FixedRegulator, r.beta = β → ∀ U : r.gaugeConfig,
      massWeight r m U / massZ r m ≤ Real.exp (Fintype.card (Site r.geometry.n) * C) := by
  obtain ⟨q,hq,hZ⟩ := partition_floor β m hm ht
  obtain ⟨M,hM,hW⟩ := weight_ceiling β
  have hM' := zero_lt_one.trans_le hM
  refine ⟨Real.log (max 1 (M^16 / q)),Real.log_nonneg (le_max_left _ _),?_⟩
  intro r hr U
  have h : massWeight r m U ≤ (M^16)^Fintype.card (Site r.geometry.n) := by
    by_cases ha : gaugeDensity r.beta U = 0
    · rw [massWeight,ha,zero_mul]; positivity
    have hv := (vacuum_bounds r.beta U m r.geometry.even ha hm ht).2
    apply (mul_le_of_le_one_right (density_nonneg _ _) hv).trans
    rw [hr]
    exact gauge_ceiling β M hM hW U
  rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
  apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ M^16/q) (le_max_right 1 _) _)
  rw [div_pow]
  exact div_le_div₀ (by positivity) h (by positivity) (hZ r hr)

end Thermal.Su2Construction
end
