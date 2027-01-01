import TargetBareDifferences.Array
import TargetReconstruction.OneInputs

/-! Construction only, conditional. Subsequence order and schedule zero are unchanged. The estimates and measured fields have to be provided before energy selection. -/

namespace TargetBareDifferences
noncomputable section
open TargetReconstruction Filter Topology MeasureTheory Paper
open scoped Topology
theorem original_list
    (P : Energy.Schedules) (even : ∀ i, ∀ᶠ n in atTop, Even (P.n 0 i n).val)
    (est : P.Estimates)
    (fit : ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q →
      ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ᵐ δ : ℝ ∂volume.restrict P.model.window,
        ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r : ℕ → ℝ) (B : ℝ),
        (∀ m, P.model.Seen δ (q (s m)) (c ∘ z) (H m) (r m)) → (∀ m, H m ≤ B) →
        ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧ ∃ e : ℕ → ℝ,
          (∀ m, Tendsto (fun n => P.model.en (q (s (v m))) (c (z (t n))) δ) atTop (𝓝 (e m))) ∧
          supplied P.c (fun m => P.p (q (s (v m))))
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
  exact ⟨t,v,ht,hv,e,hE,obtain_array P.cutoff (fun m => P.period _)
    (fun m => (P.sites _).comp cn) (P.periods.comp cp)
    (P.cells.imp fun ℓ h => ⟨h.1,cp.eventually h.2⟩)
    (fun m => cn.eventually (even _)) arr⟩

theorem construction
    (P : Energy.Schedules) (even : ∀ i, ∀ᶠ n in atTop, Even (P.n 0 i n).val)
    (est : P.Estimates)
    (fit : ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q →
      ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ᵐ δ : ℝ ∂volume.restrict P.model.window,
        ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r : ℕ → ℝ) (B : ℝ),
        (∀ m, P.model.Seen δ (q (s m)) (c ∘ z) (H m) (r m)) → (∀ m, H m ≤ B) →
        ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧ ∃ e : ℕ → ℝ,
          (∀ m, Tendsto (fun n => P.model.en (q (s (v m))) (c (z (t n))) δ) atTop (𝓝 (e m))) ∧
          supplied P.c (fun m => P.p (q (s (v m))))
            (fun m n => P.n 0 (q (s (v m))) (c (z (t n))))
            (fun m n => (P.b 0 (q (s (v m))) (c (z (t n))) δ).re) e) :
    Paper.SuperYangMills := by
  obtain ⟨I,_⟩ := original_list P even est fit
  exact TargetReconstruction.rootFromOne ⟨I⟩

end
end TargetBareDifferences

#print axioms TargetBareDifferences.original_list
#print axioms TargetBareDifferences.construction
