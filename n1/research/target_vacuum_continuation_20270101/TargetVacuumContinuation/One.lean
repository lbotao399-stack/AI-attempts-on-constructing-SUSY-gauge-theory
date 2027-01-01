import TargetVacuumContinuation.Estimates

/-! The option to install the canonical continuations leaves the entire selection and array clause on the real data. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open TargetReconstruction.Energy Set
variable {P : Schedules} (H : Continuations P)

/-- The arrays field from the target, with its original order of choices. -/
def arrays (P : Schedules) : Prop :=
  ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q → ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ᵐ δ : ℝ ∂volume.restrict P.model.window,
    ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r : ℕ → ℝ) (B : ℝ), (∀ m, P.model.Seen δ (q (s m)) (c ∘ z) (H m) (r m)) → (∀ m, H m ≤ B) →
      ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧ ∃ e : ℕ → ℝ,
        (∀ m, Tendsto (fun n => P.model.en (q (s (v m))) (c (z (t n))) δ) atTop (𝓝 (e m))) ∧
        ∃ a : OneArray P.c (fun m => P.p (q (s (v m)))) (fun m n => P.n 0 (q (s (v m))) (c (z (t n)))) (fun m n => (P.b 0 (q (s (v m))) (c (z (t n))) δ).re) e, a.Products

theorem window_real {P : Schedules} (w : 0 < P.C₁) {δ : ℝ} (h : δ ∈ P.model.window) :
    δ ∈ Icc P.lo P.hi := by
  change P.lo + P.C₁ ≤ δ ∧ δ ≤ P.hi - P.C₁ at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem same_arrays (w : 0 < P.C₁) : arrays (continued H) ↔ arrays P := by
  constructor
  · intro a c q hc hq
    obtain ⟨z,hz,f⟩ := a c q hc hq
    refine ⟨z,hz,?_⟩
    change ∀ᵐ δ : ℝ ∂volume.restrict P.model.window, _ at f
    filter_upwards [f,ae_restrict_mem measurableSet_Icc] with δ r hδ
    intro s hs d v B hd hb
    exact r s hs d v B (fun m => (seen_iff H _ _ (window_real w hδ) _ _).mpr (hd m)) hb
  · intro a c q hc hq
    obtain ⟨z,hz,f⟩ := a c q hc hq
    refine ⟨z,hz,?_⟩
    change ∀ᵐ δ : ℝ ∂volume.restrict P.model.window, _
    filter_upwards [f,ae_restrict_mem measurableSet_Icc] with δ r hδ
    intro s hs d v B hd hb
    exact r s hs d v B (fun m => (seen_iff H _ _ (window_real w hδ) _ _).mp (hd m)) hb

def install (ev : ∀ i, ∀ᶠ n in atTop, Even (P.n 0 i n).val)
    (est : (continued H).Estimates) (a : arrays P) : OneInputs fun o => o.Products :=
  ⟨continued H, ev, est, (same_arrays H est.C₁).mpr a⟩

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.arrays
#print axioms TargetVacuumContinuation.window_real
#print axioms TargetVacuumContinuation.same_arrays
#print axioms TargetVacuumContinuation.install
