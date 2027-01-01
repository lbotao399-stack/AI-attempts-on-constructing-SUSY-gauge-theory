import TargetReconstruction.Auxiliary.Words
import TargetReconstruction.EnergyFamily
import TargetReconstruction.Statements.OneInputs

/-! `RootFromOne`: the one list gives the target. The selection of the coupling and of the subsequences does not look at what is asked of the array, so it is stated once for any property `A` of the thinned lattices (`Energy.Schedules.Estimates.select`). -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Set Paper
open scoped Topology
noncomputable section

/-- **Choose the cutoffs before the coupling, for any property `A` of the lattices.** The argument of `FamilyInputs.select`. -/
theorem Energy.Schedules.Estimates.select {P : Energy.Schedules} (E : P.Estimates) (A : (ℕ → ℝ) → (ℕ → ℕ → ℕ+) → (ℕ → ℕ → ℝ) → (ℕ → ℝ) → Prop)
    (arrays : ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q → ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ᵐ δ : ℝ ∂volume.restrict P.model.window,
      ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r : ℕ → ℝ) (B : ℝ), (∀ m, P.model.Seen δ (q (s m)) (c ∘ z) (H m) (r m)) → (∀ m, H m ≤ B) →
        ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧ ∃ e : ℕ → ℝ,
          (∀ m, Tendsto (fun n => P.model.en (q (s (v m))) (c (z (t n))) δ) atTop (𝓝 (e m))) ∧
          A (fun m => P.p (q (s (v m)))) (fun m n => P.n 0 (q (s (v m))) (c (z (t n)))) (fun m n => (P.b 0 (q (s (v m))) (c (z (t n))) δ).re) e) :
    ∃ δ ∈ Ioo P.lo P.hi, ∃ c q : ℕ → ℕ, StrictMono c ∧ StrictMono q ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      A (fun m => P.p (q m)) (fun m n => P.n 0 (q m) (c n)) (fun m n => (P.b 0 (q m) (c n) δ).re) e := by
  obtain ⟨c, q, hc, hq, H, r, all⟩ := Energy.selectionFamily P.family (E.good Energy.quotientSmooth)
  obtain ⟨z, hz, arrays⟩ := arrays c q hc hq
  have window : volume P.model.window ≠ 0 := by
    have h0 := E.C₁
    have h1 := E.space
    change volume (Icc (P.lo + P.C₁) (P.hi - P.C₁)) ≠ 0
    simp only [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  haveI : NeBot (ae (volume.restrict (P.family.slice 0).window)) := ae_neBot.2 fun h => window (Measure.restrict_eq_zero.1 h)
  obtain ⟨δ, ⟨hI, hA, small, s, hs, B, hB⟩, hT⟩ := (all.and arrays).exists
  have seen (m : ℕ) : P.model.Seen δ (q (s m)) (c ∘ z) (H (s m) δ) (r (s m) δ) := by
    have h := (hA (s m)).1
    exact ⟨h.pos, h.vacuum.comp hz.tendsto_atTop, h.ratio.comp hz.tendsto_atTop⟩
  obtain ⟨t, v, ht, hv, e, he, A⟩ := hT s hs (fun m => H (s m) δ) (fun m => r (s m) δ) B seen hB
  refine ⟨δ, hI, c ∘ z ∘ t, q ∘ s ∘ v, hc.comp (hz.comp ht), hq.comp (hs.comp hv), e, ?_, A⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(hs.comp hv).tendsto_atTop.eventually (small (ε / 2) (half_pos hε))] with m hm
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (le_of_tendsto (he m).abs ((hz.comp ht).tendsto_atTop.eventually hm)) (half_lt_self hε)

variable {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}

/-- Raw labels for the mixing matrices of the array. -/
theorem OneArray.bare (A : OneArray c p N β e) : ∃ (X : RawArray p N A.Z) (ι : Bare →ₗ[ℂ] X.R), IsBare X A.mix ι := by
  have h1 : RightAngle (-1) (-1) := by
    have h : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
    exact ⟨h, h, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩
  exact bareArray p N A.Z A.mix A.blocks A.antisymmetric fun m n => A.turns m n _ _ h1

/-- The laws of each limit of the cutoffs. The positivity uses the comparison for whole words and the exact positivity of the auxiliary integral. -/
theorem OneArray.laws (A : OneArray c p N β e) (X : RawArray p N A.Z) (ι : Bare →ₗ[ℂ] X.R) (hX : IsBare X A.mix ι) (cutoff : IsCutoff c)
    (period : ∀ m, 0 < p m) (even : ∀ m, ∀ᶠ n in atTop, Even (N m n).val) : ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S → X.Laws S := fun φ S hφ hS =>
  ⟨rotationFromReference _ _ _ _ _ _ X ι cutoff period hX (referenceFromNull _ _ _ _ _ _ X ι A.ref cutoff period hX A.turns A.equivariant (A.null X ι hX)) φ S hφ hS,
    fun m => (A.comparison X ι hX m).elim fun C => reflectionFromWords Step05.auxiliaryPositive _ _ _ _ _ X m cutoff (period m) (even m) C φ S hφ hS, A.many X ι hX φ S hφ hS⟩

/-- **The one list asks no more than `FamilyInputs`.** -/
theorem oneAsksNoMore : OneAsksNoMore := fun I => by
  refine ⟨⟨I.P, I.even, I.estimates, fun c q hc hq => ?_⟩, rfl⟩
  obtain ⟨z, hz, h⟩ := I.arrays c q hc hq
  refine ⟨z, hz, h.mono fun δ h s hs H r B hS hB => ?_⟩
  obtain ⟨t, v, ht, hv, e, he, a, Q⟩ := h s hs H r B hS hB
  exact ⟨t, v, ht, hv, e, he, ⟨a.Z, a.mix, a.ref, a.blocks, a.antisymmetric, a.turns, a.equivariant, a.null,
    fun X ι hX m => (a.comparison X ι hX m).elim (wordsFromFields _ _ _ _ _ X m), a.many, a.energy⟩, Q⟩

/-- **The target from the one list.** Conditional: no clause of `OneInputs` is proved. -/
theorem rootFromOne : RootFromOne := by
  rintro ⟨I⟩
  obtain ⟨δ, hI, c, q, hc, hq, e, he, A, Q⟩ := I.estimates.select (fun p N β e => ∃ a : OneArray I.P.c p N β e, a.Products) I.arrays
  have hqs := hq.tendsto_atTop
  have hct := hc.tendsto_atTop
  obtain ⟨X, ι, hX⟩ := A.bare
  refine Products.root X I.P.cutoff (fun m => I.P.period _) (I.P.periods.comp hqs) (I.P.cells.imp fun ℓ h => ⟨h.1, hqs.eventually h.2⟩)
    (fun m => (I.P.sites _).comp hct) (fun m => (I.estimates.weak _ δ (Ioo_subset_Icc_self hI)).comp hct) A.blocks (Q.1 X ι hX) Q.2
    (A.laws X ι hX I.P.cutoff (fun m => I.P.period _) fun m => hct.eventually (I.even _)) fun φ ψ S W hφ hψ hS hW => ?_
  obtain ⟨ℓ, t, ht, hℓ, h⟩ := A.energy X ι hX φ ψ S W hφ hψ hS hW
  exact h (tendsto_nhds_unique hℓ (he.comp (hψ.comp ht).tendsto_atTop)).le

/-- The same statement with its hypothesis written out. Conditional, as `rootFromOne` says. -/
theorem superYangMills_of_one (h : Nonempty (OneInputs fun a => a.Products)) : Paper.SuperYangMills := rootFromOne h

end
end TargetReconstruction
