import Step16Prep.TargetLimit

/-! Actual canonical-hierarchy alternative, matching Limits §§3–5 and
#2018's step15-16-18 source-level receiver. The canonical prescribed
coincident hierarchy is used for compact limits. Literal Target fields
are identified only in the cutoff limit at each fixed period and on
strict-time tests, not through a fictitious finite coincident equality. -/
open Filter
open scoped SchwartzMap Topology
noncomputable section
namespace Step16Prep
open Paper Step16Joint

/-- Canonical compact limit extends to a joint tempered distribution,
preserving its prescribed contacts. The literal physical Target has the
same iterated cutoff-first/volume limit on its strict-time tests. Physical
canonical normalization/field comparisons and limit inputs remain explicit. -/
theorem actualTargetCanonicalIteratedExtension
    {k : ℕ} (l : Fin k → Field)
    (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ) (c : SU2 → ℝ)
    (Z : ℕ → ℕ → Matrix Field Field ℂ)
    (canonical : ℕ → ℕ → (compactTests k →ₗ[ℂ] ℂ))
    (per : ℕ → (compactTests k →ₗ[ℂ] ℂ))
    (L : compactTests k →ₗ[ℂ] ℂ)
    (hcut : ∀ p f, Tendsto (fun j => canonical p j f) atTop (𝓝 (per p f)))
    (hvol : ∀ f, Tendsto (fun p => per p f) atTop (𝓝 (L f)))
    (hidentify : ∀ p (f : 𝓢(Fin k → Space, ℂ)) (hf : Paper.TimeOrdered f),
      Tendsto
        (fun j => Paper.latticeCorrelation (N:=N p j) (a p j) (β p j) c (Z p j) l f -
          canonical p j ⟨f, hf.1⟩) atTop (𝓝 0))
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hlocal : ∀ i (f : 𝓢(JointSpace k, ℂ)) (M : ℝ), 0 ≤ M →
      (∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j
        (fun y => partitionBump k i y * f y) x‖ ≤ M) →
      ‖L (localize k i f)‖ ≤ C * M) :
    ∃ D : 𝓢(Fin k → Space, ℂ) →L[ℂ] ℂ,
      (∀ f : compactTests k, D (f : 𝓢(Fin k → Space, ℂ)) = L f) ∧
      ∀ (f : 𝓢(Fin k → Space, ℂ)) (hf : Paper.TimeOrdered f),
        (∀ p, Tendsto
          (fun j => Paper.latticeCorrelation (N:=N p j) (a p j) (β p j) c (Z p j) l f)
          atTop (𝓝 (per p ⟨f, hf.1⟩))) ∧
        Tendsto (fun p => per p ⟨f, hf.1⟩) atTop (𝓝 (D f)) := by
  let D := extendCompactLimit k r L C hC hlocal
  have hD : ∀ f : compactTests k, D (f : 𝓢(Fin k → Space, ℂ)) = L f :=
    extendCompactLimit_agrees k r L C hC hlocal
  refine ⟨D,hD,?_⟩
  intro f hf
  let fc : compactTests k := ⟨f,hf.1⟩
  constructor
  · intro p
    have h := (hidentify p f hf).add (hcut p fc)
    simpa only [fc, sub_add_cancel, zero_add] using h
  · have h := hvol fc
    rw [← hD fc] at h
    exact h

#print axioms actualTargetCanonicalIteratedExtension
end Step16Prep
