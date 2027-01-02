import TargetLocalNoise.Integrate

/-! Six differentiations with the same unnormalized joint law. The cost integral splits into its deterministic and noisy terms. -/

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
def average (μ : Measure Ω) (ρ : Chart N) (f : GaugeField N → ℂ) (A : Ω → E → Frame N)
    (Q : Ω → E → ℂ) (z : E) := ∫ w, readout ρ f A Q w z ∂μ

def cost (M r s a v j : ℝ) :=
  729 * (720 * M * r^3 + 2 * M * s^2) * v + 729 * 4326 * M * a * j

variable [FiniteDimensional ℝ E]
theorem short (h : LocalLaw ρ P f T r s a)
    (hp : ∀ᵐ w ∂μ, Realization ρ f T M r a A Q B K w)
    (hb : Integrable B μ) (ht : Integrable (fun w => B w * loss (K w)) μ)
    {S : Set E} (hs : ball 0 1 ⊆ closure S)
    (hc : ∀ x ∈ S, AEStronglyMeasurable (fun w => readout ρ f A Q w x) μ) :
    ContDiffOn ℝ 6 (average μ ρ f A Q) (closedBall 0 1) ∧
    ∀ k : ℕ, k ≤ 6 → ∀ x : E, ‖x‖ ≤ 1 →
      iteratedFDerivWithin ℝ k (average μ ρ f A Q) (closedBall 0 1) x =
        (∫ w, iteratedFDeriv ℝ k (readout ρ f A Q w) x ∂μ) ∧
      ‖iteratedFDerivWithin ℝ k (average μ ρ f A Q) (closedBall 0 1) x‖ ≤
        cost M r s a (∫ w, B w ∂μ) (∫ w, B w * loss (K w) ∂μ) := by
  have g := integrate h hp hb ht hs hc
  unfold cost
  rw [← closure_ball 0 one_ne_zero,← price M r s a hb ht]
  refine ⟨g.regular_on (unit_unique E),fun k hk x hx => ?_⟩
  exact ⟨g.exchange_on (unit_unique E) hk (unit_mem.mpr hx),
    g.norm_on (unit_unique E) hk (unit_mem.mpr hx)⟩

end
end TargetLocalNoise

#print axioms TargetLocalNoise.average
#print axioms TargetLocalNoise.cost
#print axioms TargetLocalNoise.short
