import TargetLocalNoise.Labels

/-! Summing a specified label after the common integration. The support of an exceptional price is never replaced by its complement. -/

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
variable {V : Ω → ℝ}
theorem Six.priced {u : ℝ} (h : Six μ ρ f A Q u) : Priced (average μ ρ f A Q) u :=
  ⟨h.1,fun k hk x hx => (h.2 k hk x hx).2.2⟩

theorem Six.extract {u : ℝ} (h : Six μ ρ f A Q u) (χ : E → ℂ) :
    ‖average μ ρ f A Q 0‖ ≤ u ∧ Priced (centered (average μ ρ f A Q)) u ∧
    centered (average μ ρ f A Q) 0 = 0 ∧ ∀ x,
      χ x * average μ ρ f A Q x = average μ ρ f A Q 0 +
        χ x * centered (average μ ρ f A Q) x - (1-χ x) * average μ ρ f A Q 0 ∧
      ‖(1-χ x) * average μ ρ f A Q 0‖ ≤ ‖1-χ x‖ * u := TargetLocalNoise.extract h.priced χ

theorem marked {ι : Type*} {s : Finset ι} {f : ι → GaugeField N → ℂ}
    {A : ι → Ω → E → Frame N} {Q : ι → Ω → E → ℂ} {u : ι → ℝ}
    (h : ∀ i ∈ s, Six μ ρ (f i) (A i) (Q i) (u i))
    {c : ι → ℂ} {H : ℝ} (hp : ∑ i ∈ s, ‖c i‖*u i ≤ H) :
    ‖∑ i ∈ s, c i * average μ ρ (f i) (A i) (Q i) 0‖ ≤ H ∧
    Priced (∑ i ∈ s, c i • centered (average μ ρ (f i) (A i) (Q i))) H ∧
    ∀ χ : ι → E → ℂ, ∀ x, ∀ p : ι → ℝ, (∀ i ∈ s, ‖1-χ i x‖ ≤ p i) →
      ‖∑ i ∈ s, c i * ((1-χ i x) * average μ ρ (f i) (A i) (Q i) 0)‖ ≤
        ∑ i ∈ s, ‖c i‖ * (p i * u i) :=
  label (R:=fun i => average μ ρ (f i) (A i) (Q i)) (fun i hi => (h i hi).priced) hp

end
end TargetLocalNoise

#print axioms TargetLocalNoise.Six.priced
#print axioms TargetLocalNoise.Six.extract
#print axioms TargetLocalNoise.marked
