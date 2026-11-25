import AcceptanceSpec

set_option autoImplicit false
noncomputable section

namespace OctoberRecovery
open YM YM.Table YMReview YMReview.Acceptance Filter Set MeasureTheory
open scoped Topology BigOperators

variable {g : YangMills.GaugeGroup} {C : Family g.core}
variable {o : Extraction.Order} {S : Table C.book}

/-- At submission coupling β, link reindexing carries the normalized measure
at LGT coupling β/(g.n+1) to the public Wilson law. -/
theorem finite_law_and_mass (g : YangMills.GaugeGroup) (l : ℕ+) (β : ℝ) :
    MeasurePreserving (YMLGTBridge.configEquiv g l)
      (ymMeasure g.image (g.n+1) 4 l.val (β / (g.n+1 : ℕ)) Finset.univ)
      (YangMills.wilsonLaw g l β g.core.probHaar) ∧
    ymMeasure g.image (g.n+1) 4 l.val (β / (g.n+1 : ℕ)) Finset.univ Set.univ = 1 := by
  have hd : ((g.n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have density (U : GaugeConnection g.image 4 l.val) :
      ENNReal.ofReal (ymDensity g.image (g.n+1) 4 l.val
        (β / (g.n+1 : ℕ)) Finset.univ U) =
        YM.Wilson.weight (G := g.core) β (YMLGTBridge.configEquiv g l U) := by
    unfold ymDensity YM.Wilson.weight
    rw [YMLGTBridge.weight_eq, YMLGTBridge.partition_eq, div_mul_cancel₀ _ hd]
  have law : MeasurePreserving (YMLGTBridge.configEquiv g l)
      (ymMeasure g.image (g.n+1) 4 l.val (β / (g.n+1 : ℕ)) Finset.univ)
      (YangMills.wilsonLaw g l β g.core.probHaar) := by
    refine ⟨(YMLGTBridge.configEquiv g l).measurable, ?_⟩
    rw [YangMills.law_eq]
    ext s hs
    rw [Measure.map_apply (YMLGTBridge.configEquiv g l).measurable hs, ymMeasure,
      withDensity_apply _ ((YMLGTBridge.configEquiv g l).measurable hs), YM.Wilson.law]
    erw [withDensity_apply _ hs]
    simp_rw [density]
    exact ((YMLGTBridge.prior_preserving g l).restrict_preimage_emb
      (YMLGTBridge.configEquiv g l).measurableEmbedding s).lintegral_comp_emb
        (YMLGTBridge.configEquiv g l).measurableEmbedding _
  refine ⟨law, ?_⟩
  have mass := law.measure_preimage_equiv Set.univ
  rw [Set.preimage_univ, YangMills.law_eq] at mass
  exact mass.trans (measure_univ (μ := YM.Wilson.law g.core l β))

/-- The same family, order, table, phase data, and trace serve every clause. -/
theorem accepted_from_source_witness (hg : g.IsSimple) (F : Spec.Final C o S)
    (hr : YangMills.WilsonRegularity (YangMills.wilsonFamily C))
    (ho : (Extraction.Order.mk Extraction.Sequence.full o.per).Ordered C S)
    (hu : FullVolume.PositionsUV C Extraction.Sequence.full)
    (hs : SourceConclusions hg F) : Accepted hg F := by
  have ht : Integration.ManuscriptTraceTests.Tests.{0,0} F
      (YangMills.GaugeGroup.coreSimple hg) := by
    obtain ⟨_, _, _, _, _, _, hcore, _⟩ := hs
    exact hcore.trace
  refine {
    lattice := ?_
    phase_os := ?_
    translation := ?_
    operators := ?_
    trace_uv := ?_
    positive_lattice_probe := TwoPointScale.mass_limit F (YangMills.GaugeGroup.coreSimple hg) ht ho
    source := hs }
  · exact {
      makes := F.room.cutoff
      regular := hr
      finite_law := fun N p => (finite_law_and_mass g (C.side N p) (C.beta N p)).1
      finite_moments := YangMills.moment_eq C
      ordered := ho
      public_limit := YangMills.fromWilson C ho
      positions_uv := hu
      reference_spacing := CommonScale.reference_spacing C
      physical_side := CommonScale.physical_side C
      common_coupling := CommonScale.positive_common_reference C F.room.cutoff
      shared_kinetic_paths := CommonScale.shared_kinetic_paths C F.room.cutoff
      insertion_readout := CommonScale.reference_insertion C F.room.cutoff
      calibrated_reset := CommonScale.calibrated_reset C F }
  · have cluster := YMOSBridge.E4_cluster F
    exact {
      phase_probability := F.phase.phase.decomposition.normalized
      phase_full_support := F.phase.phase.decomposition.support
      phase_average := F.α.space.barycenter F.α.ensemble F.phase.phase.decomposition
        F.phase.phase.chosen F.room.kernel.translations
      os_and_growth := ⟨YMOSBridge.completeOS F cluster, rfl, YMOSBridge.E0_prime F cluster⟩
      normalized := YMOSBridge.normalized_zero F
      centered := YMOSBridge.centered_one F
      integrable := YMOSBridge.schwinger_integrable F
      pairing := YMOSBridge.schwinger_eq_selected_integral F
      same_trace := YMAFBridge.same_center F }
  · refine { windows := YM.Work.A01.exists_window, translation := ?_, integrable := ?_,
             window_independent := ?_ }
    · intro i n d x hx q χ hχ b B
      exact ((F.phase.phase.flux i).translation hx q hχ b d B).trans
        ((F.phase.phase.calculus i).kernels d b B hx q)
    · intro i n d x hx q χ hχ a b B
      simpa only [mul_one] using
        (Table.integrableShell hx hχ (F.phase.phase.states i).smooth
          (Fin.cons ⟨4, F.sector.energy a b⟩ (Fin.cons ⟨d, B⟩ q))
          a (fun _ => (1 : ℂ)) continuous_const)
    · intro i n d x hx q χ ψ hχ hψ b B
      exact ((F.phase.phase.flux i).translation hx q hχ b d B).trans
        ((F.phase.phase.flux i).translation hx q hψ b d B).symm
  · have localFields (d : ℕ) :
        Nonempty (S.Field d ≃ₗ[ℂ] ↥(Maxwell.shellSector g.core d)) := by
      obtain ⟨_, rank⟩ := F.phase.transport.comparator
      obtain ⟨e, _, _⟩ := rank d
      exact ⟨e.trans (Maxwell.Free.fields C.book.grid d)⟩
    refine {
      raw_exhaustive := ?_
      free_no_extra_nulls := Maxwell.Free.no_residual g.core
      free_sector := fun _ _ => Maxwell.Free.sector
      local_content := localFields
      phase_content := ?_
      dense_words := ?_
      faithful := F.realization.qt.faithful }
    · intro p hp
      classical
      refine ⟨p.support.sup Labels.height, ⟨p, ?_, hp⟩, rfl⟩
      change p ∈ MvPolynomial.restrictSupport ℂ {m | Labels.height m ≤ _}
      rw [MvPolynomial.mem_restrictSupport_iff]
      exact fun m hm => Finset.le_sup (f := (Labels.height : (Labels.Key g.core →₀ ℕ) → ℕ)) hm
    · intro i d
      obtain ⟨e⟩ := localFields d
      exact ⟨(Submodule.quotEquivOfEq _ _ (F.phase.phase.retains i d)).trans e⟩
    · rw [← F.realization.qt.total.cyclic]
      exact F.realization.qt.total.everywhere
  · have coeff : Trace.Verse.award g.core = 3 * (g.core.lieDim : ℝ) / Real.pi ^ 4 := by
      unfold Trace.Verse.award
      rw [Trace.Over.force_b]
      field_simp [(Gauge.casimir_pos (YangMills.GaugeGroup.coreSimple hg)).ne']
      ring
    have pos : 0 < 3 * (g.core.lieDim : ℝ) / Real.pi ^ 4 := coeff ▸ ht.positive
    have leading : Tendsto (fun x : SpaceTime =>
        YMAFBridge.K₂ F x * ‖x‖ ^ 8 * uvLog 1 x ^ 2)
        (𝓝[≠] 0) (𝓝 (3 * (g.core.lieDim : ℝ) / Real.pi ^ 4)) := by
      have radial := (Complex.continuous_re.tendsto _).comp
        (ht.shortDistance.comp (tendsto_norm_nhdsNE_zero (E := SpaceTime)))
      rw [coeff] at radial
      apply radial.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [YMAFBridge.K₂_radial F hx]
      simp only [Function.comp_apply, uvLog, one_mul, one_div, Complex.smul_re, smul_eq_mul]
      ring
    exact ⟨pos, leading, ⟨3 * (g.core.lieDim : ℝ) / Real.pi ^ 4, 1, pos, by norm_num, leading⟩⟩

end OctoberRecovery

#print axioms OctoberRecovery.finite_law_and_mass
#print axioms OctoberRecovery.accepted_from_source_witness
