import Step16Prep.TargetContacts
import Step16Prep.Partition

/-! Conditional exact composition for the Step16 interface in the actual
Paper.Target lattice convention. The physical local limit, its volume-
independent localized jet bound and its exact finite signed contact
decomposition are the named inputs, not asserted by this file. -/
open Filter
open scoped SchwartzMap BigOperators Topology
noncomputable section
namespace Step16Prep
open Paper Step16Joint

/-- Given the already selected compact-test limit of the actual corrected
lattice hierarchy and the source's uniform translated-box bound, extend
to a genuine joint tempered distribution. For strict-time tests the limit
is exactly that of the original Paper.latticeCorrelation. This statement
does not supply the selected sequence or prove the physical bounds. -/
theorem actualTargetTemperedExtension
    {k : ℕ} (l : Fin k → Field)
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (c : SU2 → ℝ)
    (Z : ℕ → Matrix Field Field ℂ)
    (R : ℕ → Type*) [∀ t, Fintype (R t)]
    (s : ∀ t, R t → Finset (Fin k)) (z : ∀ t, R t → (Fin k → Space))
    (n : ∀ t, R t → ℕ)
    (v : ∀ t (j : R t), Fin (n t j) → (Fin k → Space))
    (w : ∀ t, R t → ℂ)
    (hz : ∀ t j, Step16Contact.onPartialDiagonal (s t j) (z t j))
    (hnontrivial : ∀ t j, ∃ i ∈ s t j, ∃ j' ∈ s t j, i ≠ j')
    (L : compactTests k →ₗ[ℂ] ℂ)
    (hlim : ∀ f : compactTests k,
      Tendsto (fun t => correctedTargetCLM (N:=N t) (a t) (β t) c (Z t) l
        (z t) (n t) (v t) (w t) (f : 𝓢(Fin k → Space, ℂ))) atTop (𝓝 (L f)))
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hlocal : ∀ i (f : 𝓢(JointSpace k, ℂ)) (M : ℝ), 0 ≤ M →
      (∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j
        (fun y => partitionBump k i y * f y) x‖ ≤ M) →
      ‖L (localize k i f)‖ ≤ C * M) :
    ∃ D : 𝓢(Fin k → Space, ℂ) →L[ℂ] ℂ,
      (∀ f : compactTests k, D (f : 𝓢(Fin k → Space, ℂ)) = L f) ∧
      ∀ f : 𝓢(Fin k → Space, ℂ), Paper.TimeOrdered f →
        Tendsto (fun t => Paper.latticeCorrelation (N:=N t) (a t) (β t) c (Z t) l f)
          atTop (𝓝 (D f)) := by
  let D := extendCompactLimit k r L C hC hlocal
  have hD : ∀ f : compactTests k, D (f : 𝓢(Fin k → Space, ℂ)) = L f :=
    extendCompactLimit_agrees k r L C hC hlocal
  refine ⟨D, hD, ?_⟩
  intro f hf
  let fc : compactTests k := ⟨f, hf.1⟩
  have h := hlim fc
  have htarget : (fun t => correctedTargetCLM (N:=N t) (a t) (β t) c (Z t) l
      (z t) (n t) (v t) (w t) (fc : 𝓢(Fin k → Space, ℂ))) =
      (fun t => Paper.latticeCorrelation (N:=N t) (a t) (β t) c (Z t) l f) := by
    funext t
    exact correctedTargetCLM_timeOrdered (a t) (β t) c (Z t) l (s t) (z t) (n t)
      (v t) (w t) (hz t) (hnontrivial t) f hf
  rw [htarget, ← hD fc] at h
  exact h

#print axioms actualTargetTemperedExtension
end Step16Prep
