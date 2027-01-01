import TargetBareSeeds.TestsOnly

/-! Application to the original list with seed data only for the array tests. The schedule, the ordered choices and the physical input still required for the last readings are preserved. -/

namespace TargetBareSeeds
noncomputable section
open TargetReconstruction Filter Topology MeasureTheory Paper
open scoped Topology
theorem one_inputs
    (P : Energy.Schedules) (even : ∀ i, ∀ᶠ n in atTop, Even (P.n 0 i n).val)
    (est : P.Estimates)
    (fit : ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q →
      ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ᵐ δ : ℝ ∂volume.restrict P.model.window,
        ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r : ℕ → ℝ) (B : ℝ),
        (∀ m, P.model.Seen δ (q (s m)) (c ∘ z) (H m) (r m)) → (∀ m, H m ≤ B) →
        ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧ ∃ e : ℕ → ℝ,
          (∀ m, Tendsto (fun n => P.model.en (q (s (v m))) (c (z (t n))) δ) atTop (𝓝 (e m))) ∧
          sources P.c (fun m => P.p (q (s (v m))))
            (fun m n => P.n 0 (q (s (v m))) (c (z (t n))))
            (fun m n => (P.b 0 (q (s (v m))) (c (z (t n))) δ).re) e) :
    ∃ A : OneInputs fun a => a.Products, A.P = P := by
  refine ⟨⟨P,even,est,?_⟩,rfl⟩
  intro c q hc hq
  obtain ⟨z,hz,good⟩ := fit c q hc hq
  refine ⟨z,hz,good.mono fun δ h s hs H r B hS hB => ?_⟩
  obtain ⟨t,v,ht,hv,e,hE,arr⟩ := h s hs H r B hS hB
  have cp := (hq.comp (hs.comp hv)).tendsto_atTop
  have cn := (hc.comp (hz.comp ht)).tendsto_atTop
  have source := (equivalent P.cutoff (fun _ => P.period _)
    (fun _ => (P.sites _).comp cn) (P.periods.comp cp)).mp arr
  exact ⟨t,v,ht,hv,e,hE,TargetBareDifferences.obtain_array P.cutoff (fun _ => P.period _)
    (fun _ => (P.sites _).comp cn) (P.periods.comp cp)
    (P.cells.imp fun ℓ h => ⟨h.1,cp.eventually h.2⟩)
    (fun _ => cn.eventually (even _)) source⟩

theorem construction
    (P : Energy.Schedules) (even : ∀ i, ∀ᶠ n in atTop, Even (P.n 0 i n).val)
    (est : P.Estimates)
    (fit : ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q →
      ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ᵐ δ : ℝ ∂volume.restrict P.model.window,
        ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r : ℕ → ℝ) (B : ℝ),
        (∀ m, P.model.Seen δ (q (s m)) (c ∘ z) (H m) (r m)) → (∀ m, H m ≤ B) →
        ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧ ∃ e : ℕ → ℝ,
          (∀ m, Tendsto (fun n => P.model.en (q (s (v m))) (c (z (t n))) δ) atTop (𝓝 (e m))) ∧
          sources P.c (fun m => P.p (q (s (v m))))
            (fun m n => P.n 0 (q (s (v m))) (c (z (t n))))
            (fun m n => (P.b 0 (q (s (v m))) (c (z (t n))) δ).re) e) :
    Paper.SuperYangMills := by
  obtain ⟨I,_⟩ := one_inputs P even est fit
  exact TargetReconstruction.rootFromOne ⟨I⟩

end
end TargetBareSeeds

#print axioms TargetBareSeeds.one_inputs
#print axioms TargetBareSeeds.construction
