import TargetReconstruction.VacuumSectors.Nodes
import TargetReconstruction.Identities

/-! # `Sectors` from its nodes -/

namespace TargetReconstruction.Donor
open MeasureTheory Filter Complex Matrix Paper GoT LatticeGap LatticeDag.Sectors
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-- The donors together. -/
theorem almostPure_of (lf : LorentzFixed) (cm : CentralMeasure) (sf : SectorFibres) (sv : SectorVacuum) : AlmostPure := by
  intro T hL hR hF hl hr
  obtain ⟨C⟩ := cm T hL hF hl hr
  obtain ⟨F, laws⟩ := sf T hL hR hF hr C fun E hE A v => res_lor hF hr C (lf T hL hR hF hl hr) hE A v
  have mean (l : List (T.L × GoT.Test)) (hl : ∀ q ∈ l, HasCompactSupport q.2) :
      Integrable (fun a => vev (F a).theory l) C.μ ∧ ∫ a, vev (F a).theory l ∂C.μ = vev T l := by
    obtain ⟨i, e⟩ := laws.value l hl
    have := e Set.univ MeasurableSet.univ
    rw [setIntegral_univ, C.univ] at this
    exact ⟨i, this⟩
  have ff : ∀ᵐ a ∂C.μ, Fields (F a).theory := laws.fields.mono fun a h =>
    { h with cyclic := LocalCore.cyclic ⟨h.vacuum_trans, h.field_trans⟩ h.dense }
  let D : Decomposition T := { Λ := C.Λ, μ := C.μ, prob := C.prob, F := F }
  have cone : ∀ᵐ a ∂C.μ, (F a).U.SpectrumIn GoT.forwardCone := spectrum_descends (D := D) hL hF mean ff hr.spectrum
  refine ⟨C, F, laws, ?_⟩
  filter_upwards [ff, cone, sv T hL hF hr C F laws (ff.and cone), laws.field_lor, locality_descends (D := D) hL hF hl mean ff cone]
    with a h1 h2 h3 h4 h5
  exact ⟨h1, LatticeDag.relativity_of_unique h1.vacuum_trans h3 h2 h4, h5, h3⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A sector outside the null set has all the properties that the reconstruction gives. -/
theorem old_sector {o : TargetReconstruction.Ops V} {d : ℕ → Submodule ℂ V} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : PoincareRep H} {Ω : U.smooth} {φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth} (F : Sector (leveled o d U Ω φ))
    (h : OnePure F.theory) (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ) (hW : ∀ k v, LatticeGap.Continues F.theory v (W k v)) :
    Old o F.U F.Ω F.field W where
  fields := { h.fields with }
  spectrum := h.relativity.spectrum
  vacuum_lor := h.relativity.vacuum_lor
  covariant := h.relativity.field_lor
  even v w f g s e := h.locality.local_even v w e f g s
  odd v w f g s e e' := h.locality.local_odd v w e e' f g s
  continues := hW
  total := by
    refine dense_closure.mp ((GoT.Energy.dense_smear F.U GoT.Proof.SymbolBound h.relativity.spectrum).mono fun w hw => ?_)
    have hs : w ∈ F.U.smooth := Submodule.span_le.mpr (by rintro _ ⟨f, v, rfl⟩; exact Band.smear_mem_smooth _ f v) hw
    refine Metric.mem_closure_iff.mpr fun s s0 => ?_
    obtain ⟨u, hu, e⟩ := h.fields.cyclic ⟨w, hs⟩ 0 s s0
    rw [Point.energy_zero] at e
    exact ⟨u, ⟨u, hu, rfl⟩, by rw [dist_eq_norm]; exact e⟩

/-- **`Sectors` from its nodes.** -/
theorem sectors_of (hA : FromWightman) (hB : Levels) (hC : AlmostPure) (hK : TubeKernel) (hU : UniformSmearing) (hS : SmearedAverage)
    (hE : SectorCoordinates) (hW : ForOld Wightman) (hR : RegularCoordinates) : TargetReconstruction.Sectors := by
  intro V _ _ o T hT rT b
  obtain ⟨H, _, _, _, U, Ω, φ, W, old, rfl⟩ : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (U : PoincareRep H)
      (Ω : U.smooth) (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth) (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ),
      Old o U Ω φ W ∧ T = new U Ω φ W := by
    obtain ⟨U, Ω, φ, W, h⟩ := hA V o T hT rT
    exact ⟨T.H, _, _, _, U, Ω, φ, W, h⟩
  obtain ⟨d, d1, d2, d3⟩ := hB V o b
  choose R hR' using hK
  have hF : Fields (leveled o d U Ω φ) := { old.fields with }
  have hL : LabelSpaces (leveled o d U Ω φ) := ⟨d1, d2⟩
  have hr : Relativity (leveled o d U Ω φ) := ⟨old.spectrum, old.vacuum_lor, old.covariant⟩
  have hl : Locality (leveled o d U Ω φ) := ⟨fun v w e f g s => old.even v w f g s e, fun v w e e' f g s => old.odd v w f g s e e'⟩
  obtain ⟨C, F, laws, hp⟩ := hC (leveled o d U Ω φ) hL ⟨d3, o.polynomial⟩ hF hl hr
  obtain ⟨good, Φ, G⟩ := hU _ hL hF old.spectrum C F laws hp
  obtain ⟨av, bd, pt⟩ := hE V o d H U Ω φ W old R hR' C F good Φ G
  have os (s : good) : Old o (F s).U (F s).Ω (F s).field fun k v z => ⟪((F s).Ω : (F s).H), Φ s k v (R k z)⟫_ℂ :=
    old_sector (F s) (G.pure s s.2) _ fun k v => (hR' k).continues _ (G.pure s s.2).fields (G.pure s s.2).relativity.spectrum v _ (G.smearing s s.2 k v)
  have ws (s : good) : Wightman o (sectorTheory F Φ R s) := hW V o _ _ _ _ _ (os s)
  have rs (s : good) : Regular (sectorTheory F Φ R s) := hR V o _ _ _ _ _ (os s)
  have hg : ∀ᵐ a ∂C.μ, a ∈ good := by rw [ae_iff]; exact G.null
  have em : MeasurableEmbedding (Subtype.val : good → C.Λ) := .subtype_coe G.meas
  have mp : MeasurePreserving (Subtype.val : good → C.Λ) (C.μ.comap Subtype.val) C.μ :=
    ⟨measurable_subtype_coe, by rw [map_comap_subtype_coe G.meas, Measure.restrict_eq_self_of_ae_mem hg]⟩
  have int {f : C.Λ → ℂ} (h : Integrable f C.μ) : Integrable (fun s : good => f s) (C.μ.comap Subtype.val) := mp.integrable_comp_of_integrable h
  have eq (f : C.Λ → ℂ) : ∫ s : good, f s ∂(C.μ.comap Subtype.val) = ∫ a, f a ∂C.μ := mp.integral_comp em f
  have eqA (f : C.Λ → ℂ) (A : Set good) : ∫ s in A, f s ∂(C.μ.comap Subtype.val) = ∫ a in Subtype.val '' A, f a ∂C.μ :=
    mp.setIntegral_image_emb em f A |>.symm
  have pr : IsProbabilityMeasure (C.μ.comap (Subtype.val : good → C.Λ)) := by
    have := C.prob
    exact ⟨by rw [← Set.preimage_univ (f := (Subtype.val : good → C.Λ)), mp.measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]⟩
  have part : ∀ A : Set good, MeasurableSet A → ∃ Ω' : (new U Ω φ W).domain, (∀ a, (new U Ω φ W).poincare a 1 Ω' = Ω') ∧
      (A = Set.univ → (Ω' : (new U Ω φ W).H) = (new U Ω φ W).vacuum) ∧ ∀ w : List (V × TargetReconstruction.Test),
        Integrable (fun s : good => ⟪(sectorTheory F Φ R s).vacuum, (sectorTheory F Φ R s).word w ⟨(sectorTheory F Φ R s).vacuum,(ws s).vacuum_mem⟩⟫_ℂ)
          (C.μ.comap Subtype.val) ∧
        ∫ s in A, ⟪(sectorTheory F Φ R s).vacuum, (sectorTheory F Φ R s).word w ⟨(sectorTheory F Φ R s).vacuum,(ws s).vacuum_mem⟩⟫_ℂ
          ∂(C.μ.comap Subtype.val) = ⟪(Ω' : (new U Ω φ W).H), (new U Ω φ W).word w ⟨(new U Ω φ W).vacuum,hT.vacuum_mem⟩⟫_ℂ := by
    intro A hA
    by_cases hu : A = Set.univ
    · obtain ⟨Ω', h1, h2, h3⟩ := pt Set.univ MeasurableSet.univ
      refine ⟨Ω', h1, fun _ => h2 rfl, fun w => ⟨int (h3 w).1, ?_⟩⟩
      rw [← (h3 w).2, hu, setIntegral_univ, setIntegral_univ]
      exact eq (fun a => ⟪(sectorTheory F Φ R a).vacuum, (sectorTheory F Φ R a).word w ⟨(sectorTheory F Φ R a).vacuum, (F a).Ω.2⟩⟫_ℂ)
    · obtain ⟨Ω', h1, -, h3⟩ := pt (Subtype.val '' A) (em.measurableSet_image.mpr hA)
      refine ⟨Ω', h1, fun h => absurd h hu, fun w => ⟨int (h3 w).1, ?_⟩⟩
      rw [← (h3 w).2]
      exact eqA (fun a => ⟪(sectorTheory F Φ R a).vacuum, (sectorTheory F Φ R a).word w ⟨(sectorTheory F Φ R a).vacuum, (F a).Ω.2⟩⟫_ℂ) A
  refine ⟨good, inferInstance, C.μ.comap Subtype.val, fun s => sectorTheory F Φ R s, {
    prob := pr
    wightman := ws
    regular := rs
    unique := fun s ψ h => ?_
    average := fun v z hz => ⟨int (av v z hz).1, (eq _).trans (av v z hz).2⟩
    bounded := fun v K h1 h2 => by
      obtain ⟨c, h⟩ := bd v K h1 h2
      exact ⟨c, fun s z hz => h s s.2 z hz⟩
    smeared := fun {k} v f hf => hS good _ k (fun s z => (sectorTheory F Φ R s).continued v z) _ (fun s => ((ws s).analytic v).continuousOn)
      (fun z hz => ⟨int (av v z hz).1, (eq _).trans (av v z hz).2⟩) (fun K h1 h2 => by
        obtain ⟨c, h⟩ := bd v K h1 h2
        exact ⟨c, fun s z hz => h s s.2 z hz⟩) f hf
    part := part
    equation := ?_ }⟩
  · have := (G.pure s s.2).unique ψ fun x => by
      have := h (toOld.symm x)
      simp [sectorTheory, new] at this
      exact this
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨z, hz.symm⟩
  · obtain ⟨Ω', -, h2, h3⟩ := part Set.univ MeasurableSet.univ
    refine TargetReconstruction.equation_of o _ hT b _ _ ws rs fun w => ?_
    simpa only [setIntegral_univ, h2 rfl] using h3 w

end
end TargetReconstruction.Donor
