import Step16Prep.TargetRegularity
import Step16Prep.ContactFourier

/-! The exact Target finite functional plus arbitrary finite signed local
partial-diagonal jets. The actual Products decomposition into such
coefficients is a separate physical supplier and is not assumed proven. -/
open scoped SchwartzMap BigOperators
noncomputable section
namespace Step16Prep
open Paper

/-- A corrected finite joint functional for a chosen finite local contact
prescription. All signed coefficients are explicit. -/
def correctedTargetCLM {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ)
    (Z : Matrix Field Field ℂ) {k : ℕ} (l : Fin k → Field)
    {R : Type*} [Fintype R] (z : R → (Fin k → Space)) (n : R → ℕ)
    (v : ∀ r, Fin (n r) → (Fin k → Space)) (w : R → ℂ) :
    𝓢(Fin k → Space, ℂ) →L[ℂ] ℂ :=
  rawTargetCLM (N:=N) a β c Z l + Step16Contact.finiteJetContacts z n v w

/-- On the actual strict-time tests in Paper.SuperYangMills, every prescribed
contact supported on a nontrivial partial diagonal disappears. All spectator
coordinates and derivative orders are retained. -/
theorem correctedTargetCLM_timeOrdered {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ)
    (Z : Matrix Field Field ℂ) {k : ℕ} (l : Fin k → Field)
    {R : Type*} [Fintype R] (s : R → Finset (Fin k))
    (z : R → (Fin k → Space)) (n : R → ℕ)
    (v : ∀ r, Fin (n r) → (Fin k → Space)) (w : R → ℂ)
    (hz : ∀ r, Step16Contact.onPartialDiagonal (s r) (z r))
    (hnontrivial : ∀ r, ∃ i ∈ s r, ∃ j ∈ s r, i ≠ j)
    (f : 𝓢(Fin k → Space, ℂ)) (hf : Paper.TimeOrdered f) :
    correctedTargetCLM (N:=N) a β c Z l z n v w f =
      Paper.latticeCorrelation (N:=N) a β c Z l f := by
  have h := Step16Contact.partialJetContacts_eq_zero_strictTime (fun x : Space => x 3)
    f hf.2 s z n v w hz hnontrivial
  simp only [correctedTargetCLM, ContinuousLinearMap.add_apply, h, add_zero]
  exact rawTargetCLM_apply a β c Z l f

#print axioms correctedTargetCLM
#print axioms correctedTargetCLM_timeOrdered
end Step16Prep
