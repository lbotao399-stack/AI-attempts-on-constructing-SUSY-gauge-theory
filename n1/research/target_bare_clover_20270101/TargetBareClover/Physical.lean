import TargetBareClover.Detection
import TargetBareClover.Strict
import TargetBareClover.OneArray

/-! Exact placement in the pre-existing one-array root, for each fixed schedule family. The estimates and the physical limiting statements are still required. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open MeasureTheory Filter
open scoped Topology

theorem schedule_iff (P : Energy.Schedules) :
    (∃ I : OneInputs fun a => a.Products, I.P = P) ↔
    (∀ i, ∀ᶠ n in atTop, Even (P.n 0 i n).val) ∧ P.Estimates ∧
    ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q → ∃ z : ℕ → ℕ, StrictMono z ∧
      ∀ᵐ δ : ℝ ∂volume.restrict P.model.window,
      ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r : ℕ → ℝ) (B : ℝ),
      (∀ m, P.model.Seen δ (q (s m)) (c ∘ z) (H m) (r m)) → (∀ m, H m ≤ B) →
      ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧ ∃ e : ℕ → ℝ,
      (∀ m, Tendsto (fun n => P.model.en (q (s (v m))) (c (z (t n))) δ) atTop (𝓝 (e m))) ∧
      fitted (fun m => P.p (q (s (v m)))) (fun m n => P.n 0 (q (s (v m))) (c (z (t n)))) P.c
        (fun m n => (P.b 0 (q (s (v m))) (c (z (t n))) δ).re) e := by
  constructor
  · rintro ⟨I,rfl⟩
    refine ⟨I.even,I.estimates,?_⟩
    intro c q cs qs
    obtain ⟨z,zs,hz⟩ := I.arrays c q cs qs
    refine ⟨z,zs,?_⟩
    filter_upwards [hz] with δ h
    intro s hs H r B seen bound
    obtain ⟨t,v,ht,hv,e,he,a⟩ := h s hs H r B seen bound
    exact ⟨t,v,ht,hv,e,he,(array_iff I.P.cutoff (fun _ => I.P.period _)).mp a⟩
  · rintro ⟨ev,est,k⟩
    refine ⟨⟨P,ev,est,?_⟩,rfl⟩
    intro c q cs qs
    obtain ⟨z,zs,hz⟩ := k c q cs qs
    refine ⟨z,zs,?_⟩
    filter_upwards [hz] with δ h
    intro s hs H r B seen bound
    obtain ⟨t,v,ht,hv,e,he,a⟩ := h s hs H r B seen bound
    exact ⟨t,v,ht,hv,e,he,(array_iff P.cutoff (fun _ => P.period _)).mpr a⟩

end
end TargetBareClover

#print axioms TargetBareClover.schedule_iff
