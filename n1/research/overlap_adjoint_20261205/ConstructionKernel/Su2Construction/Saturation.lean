import Su2Construction.Order

/-! A nonzero pointwise word can be detected in the actual normalized
integral. The scalar test uses the conjugate weighted coefficient. It
does not require a local inverse of the vacuum weight. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

variable (r : FixedRegulator) (m : ℝ) (q : ActualU1FiniteSourceRequest r)

theorem compact_floor (M : ℝ) (hM : 0 ≤ M) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Set.Icc 0 M, b ≤
      (denominator (n := r.geometry.n) r.beta t).re := by
  have hc : Continuous (fun t : ℝ => (denominator (n := r.geometry.n) r.beta t).re) :=
    Complex.continuous_re.comp (varying_denominator r.geometry continuous_const continuous_id)
  obtain ⟨t,ht,h⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hM) hc.continuousOn
  exact ⟨_,positive_partition r t ht.1,fun _ hu => h hu⟩

theorem measured_square :
    measured r m q (fun U => conj (coefficient r m q U)) Set.univ =
      ((∫ U, ‖coefficient r m q U‖^2 ∂linkMeasure r.geometry.n : ℝ) : ℂ) := by
  simp only [measured,Measure.restrict_univ,← integral_complex_ofReal,
    Complex.ofReal_pow,Complex.conj_mul']

theorem detect_weighted (hq : InDomain r q) :
    (∃ U, coefficient r m q U ≠ 0) ↔
      0 < (measured r m q (fun U => conj (coefficient r m q U)) Set.univ).re := by
  letI := links_full r.geometry.n
  letI := links_probability r.geometry.n
  rw [measured_square,Complex.ofReal_re]
  constructor
  · rintro ⟨U,hU⟩
    have h : Continuous (coefficient r m q) :=
      (density_continuous r m (full_covered r q hq)).div_const _
    exact (h.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun V => sq_nonneg _)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hU))
  · intro h
    by_contra! hz
    simp [hz] at h

theorem survives_in_the_integral (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) :
    ∃ f : Fin (modeCount r U) → r.slots → ℂ,
      seesModes r U f ∧
      coefficient r masslessTuning ⟨modeCount r U,fun _ => f⟩ U ≠ 0 ∧
      ∃ c : r.gaugeConfig → ℂ, Continuous c ∧
        0 < (measured r masslessTuning ⟨modeCount r U,fun _ => f⟩ c Set.univ).re := by
  obtain ⟨f,hf⟩ := first_physical_source r U ha
  let Q : ActualU1FiniteSourceRequest r := ⟨modeCount r U,fun _ => f⟩
  have hq : InDomain r Q := fun _ => continuous_covered r continuous_const
  have hx : coefficient r masslessTuning Q U ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) hf) (actual_partition_ne_zero r)
  have hc : Continuous (coefficient r masslessTuning Q) :=
    (density_continuous r masslessTuning (full_covered r Q hq)).div_const _
  exact ⟨f,(necessary_modes r U ha f hf).2,hx,_,hc.star,
    (detect_weighted r masslessTuning Q hq).mp ⟨U,hx⟩⟩

theorem saturation_all_masses (hm : 0 ≤ m) (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) :
    let k := Module.finrank ℂ (LinearMap.ker (massive U m).mulVecLin)
    (∃ f : Fin k → r.slots → ℂ, fieldWord U m k f ≠ 0) ∧
    (∀ l (f : Fin l → r.slots → ℂ), fieldWord U m l f ≠ 0 → k ≤ l) ∧
    (∀ f : Fin k → r.slots → ℂ, fieldWord U m k f ≠ 0 ↔
      ∀ z : r.slots → ℂ, massive U m *ᵥ z = 0 → (∀ j, z ⬝ᵥ f j = 0) → z = 0) := by
  rcases hm.eq_or_lt with h0 | h
  · subst m
    exact ⟨first_physical_source r U ha,fun _ f hf => (necessary_modes r U ha f hf).1,
      fun f => exact_saturation r U ha f rfl⟩
  · have hi := Matrix.mulVec_injective_of_isUnit (massive_unit r.beta U m ha h)
    have hk : Module.finrank ℂ (LinearMap.ker (massive U m).mulVecLin) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hi]
      simp
    dsimp only
    rw [hk]
    have hv : vacuum U m ≠ 0 := vacuum_nonzero r.beta U m r.geometry.even ha h
    refine ⟨⟨fun j => Fin.elim0 j,by rwa [fieldWord_empty]⟩,
      fun l _ _ => Nat.zero_le l, ?_⟩
    intro f
    have ef : f = fun j => Fin.elim0 j := funext fun j => Fin.elim0 j
    rw [ef,fieldWord_empty]
    exact ⟨fun _ z hz _ => hi (hz.trans (Matrix.mulVec_zero _).symm),fun _ => hv⟩

end XuGap.Su2Construction
end
