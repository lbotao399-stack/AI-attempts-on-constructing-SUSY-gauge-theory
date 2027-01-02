import Su2Mass.Polynomial

/-! Every gauge configuration with nonzero gauge density has a minimally saturated source detected at the endpoint. The same fixed-cutoff reading persists for all sufficiently small positive masses. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

theorem fixed_endpoint (r : FixedRegulator) (P : SourcePolynomial r) (h : finiteTest r 1 P)
    (S : Set r.gaugeConfig) :
    Tendsto (fun m => testIntegral r m P S) (𝓝[>] (0:ℝ)) (𝓝 (testIntegral r 0 P S)) := by
  have hm : Tendsto (fun m : ℝ => m) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he : Tendsto (fun m : ℝ => massPrice r * |m-0| * testNorm r 1 P)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hm.sub_const 0).abs.const_mul (massPrice r)).mul_const (testNorm r 1 P)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => norm_nonneg _) ?_)
  filter_upwards [self_mem_nhdsWithin,hm.eventually (ge_mem_nhds zero_lt_one)] with m hp hu
  exact event_difference ⟨le_of_lt hp,hu⟩ ⟨le_rfl,zero_le_one⟩ S h

theorem saturated_endpoint (r : FixedRegulator) (U : r.gaugeConfig)
    (ha : gaugeDensity r.beta U ≠ 0) :
    ∃ f : Fin (modeCount r U) → r.slots → ℂ,
      seesModes r U f ∧
      coefficient r masslessTuning ⟨modeCount r U,fun _ => f⟩ U ≠ 0 ∧
      ∃ c : r.gaugeConfig → ℂ, Continuous c ∧
        0 < (measured r masslessTuning ⟨modeCount r U,fun _ => f⟩ c Set.univ).re ∧
        Tendsto (fun m => measured r m ⟨modeCount r U,fun _ => f⟩ c Set.univ)
          (𝓝[>] 0) (𝓝 (measured r masslessTuning ⟨modeCount r U,fun _ => f⟩ c Set.univ)) ∧
        ∀ᶠ m in 𝓝[>] (0:ℝ), 0 < (measured r m ⟨modeCount r U,fun _ => f⟩ c Set.univ).re := by
  obtain ⟨f,hf,hx,c,hc,hpos⟩ := survives_in_the_integral r U ha
  let Q : ActualU1FiniteSourceRequest r := ⟨modeCount r U,fun _ => f⟩
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hp := Presentation.word (r:=r) (μ:=1) c (fun _ => f) C (fun i => len (f i))
    hc.measurable measurable_const ((norm_nonneg _).trans (hC U (Set.mem_univ _)))
    (fun _ => len_nonneg _) (fun V _ => hC V (Set.mem_univ V)) (fun _ _ _ => le_rfl)
  have ht := fixed_endpoint r (insertion r c Q.rows) ⟨_,hp⟩ Set.univ
  simp only [test_on_word _ Q] at ht
  exact ⟨f,hf,hx,c,hc,hpos,ht,(Complex.continuous_re.continuousAt.tendsto.comp ht).eventually
    (lt_mem_nhds hpos)⟩

end XuGap.Su2Construction
end
