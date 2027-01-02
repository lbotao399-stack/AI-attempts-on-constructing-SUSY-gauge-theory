import TargetLocalNoise.ClosedExchange

/-! Common-measure domination. It suffices to measure the product on any dense test list. Neither separate measurability of the factors nor a derivative-weighted change of law is required. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
open TargetLocalWard Paper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {N : ℕ+} {ρ : Chart N} {P : Set (Edge N)} {f : GaugeField N → ℂ}
variable {M r s a : ℝ} {T : E →L[ℝ] Frame N}
variable {A : Ω → E → Frame N} {Q : Ω → E → ℂ} {B K : Ω → ℝ}
open Metric

theorem unit_unique (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    UniqueDiffOn ℝ (closure (ball (0:E) 1)) := by
  refine uniqueDiffOn_convex (convex_ball _ _).closure ⟨0,?_⟩
  exact interior_maximal subset_closure isOpen_ball (mem_ball_self (by norm_num))

theorem unit_mem {z : E} : z ∈ closure (ball (0:E) 1) ↔ ‖z‖ ≤ 1 := by
  rw [closure_ball 0 one_ne_zero, mem_closedBall,dist_zero_right]

variable [FiniteDimensional ℝ E]
theorem integrate (h : LocalLaw ρ P f T r s a)
    (hp : ∀ᵐ w ∂μ, Realization ρ f T M r a A Q B K w)
    (hb : Integrable B μ) (ht : Integrable (fun w => B w * loss (K w)) μ)
    {S : Set E} (hs : ball 0 1 ⊆ closure S)
    (hc : ∀ x ∈ S, AEStronglyMeasurable (fun w => readout ρ f A Q w x) μ) :
    ClosedControl μ (ball 0 1) (readout ρ f A Q) (charge M r s a B K) := by
  have he : ∀ᵐ w ∂μ, ∀ x ∈ closure (ball (0:E) 1), ContDiffAt ℝ 6 (readout ρ f A Q w) x :=
    hp.mono fun _ hw x hx => hw.smooth x (unit_mem.mp hx)
  have hn : ∀ᵐ w ∂μ, ∀ k : ℕ, k ≤ 6 → ∀ x ∈ closure (ball (0:E) 1),
      ‖iteratedFDeriv ℝ k (readout ρ f A Q w) x‖ ≤ charge M r s a B K w :=
    hp.mono fun _ hw _ hk x hx => pointwise h hw hk x (unit_mem.mp hx)
  refine ⟨dominated_of_values isOpen_ball (payable _ _ _ _ hb ht) ?_ ?_ ?_,
    convex_ball _ _,he,hn⟩
  · intro x hx
    exact extend_measurable (F:=readout ρ f A Q) hc (hs hx)
      (he.mono fun _ hw => (hw x (subset_closure hx)).continuousAt)
  · exact he.mono fun _ hw x hx => hw x (subset_closure hx)
  · exact hn.mono fun _ hw k hk x hx => hw k hk x (subset_closure hx)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.unit_unique
#print axioms TargetLocalNoise.unit_mem
#print axioms TargetLocalNoise.integrate
