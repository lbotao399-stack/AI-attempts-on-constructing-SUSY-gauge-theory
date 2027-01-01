import ChargeLimit.Bulk.Equivalence
import ChargeLimit.ScalarLimits

/-! All signed-limit conditions retain their quantifiers, including sector integrability at every arity. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}
open ChargeLimit.Finite Ordered
open Contact (weighted)
open scoped SchwartzMap
variable {k : ℕ} {O : GaugeField (N*2) → Grassmann N}
open Cubes
variable {L : Regulators}
variable {w : ℕ → ℝ}

open Physical

structure RestrictedLimits (L : Regulators) (H : Estimates L.c) (w : ℕ → ℝ)
    {S : Type} [MeasurableSpace S] (P : Measure S) (D : S → Data) : Prop where
  scaling : L.Scaling
  fits : Fits L w
  probability : IsProbabilityMeasure P
  limits : ∀ {k : ℕ} (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)), TimeOrdered f →
    Integrable (fun s => (D s).get l f) P ∧
    Tendsto (normalized (L:=L) H w l f) atTop (𝓝 (∫ s, (D s).get l f ∂P))

variable {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data}

theorem recover {H : Estimates L.c} (h : RestrictedLimits L H w P D) : SignedLimits L P D := by
  have g := h.scaling
  refine ⟨g.cutoff,g.positive,g.spacing,g.period,g.coupling,g.parity,h.probability,?_⟩
  intro k l f hf
  exact ⟨(h.limits l f hf).1,
    (equivalence g H h.fits l f _).mpr (h.limits l f hf).2⟩

theorem localize (h : SignedLimits L P D) (H : Estimates L.c) (hw : Fits L w) :
    RestrictedLimits L H w P D := by
  have g : L.Scaling := ⟨h.cutoff,h.positive,h.spacing,h.period,h.coupling,h.parity⟩
  refine ⟨g,hw,h.probability,?_⟩
  intro k l f hf
  exact ⟨(h.limits l f hf).1,(equivalence g H hw l f _).mp (h.limits l f hf).2⟩

end ChargeLimit.Bulk
