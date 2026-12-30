import Paper.Target
import Step16Prep.TemperedLimit
import Step16Prep.ContactTaylor

/-! Exact finite joint Schwartz functional on the author's regulator.
The pointwise limit/Schwartz bound pertains to an identified, prescribed
contact-corrected functional; it cannot be inferred from the bare finite sum. -/
open Filter
open scoped SchwartzMap BigOperators Topology
noncomputable section
namespace Step16Prep
open Paper

/-- A typed copy of the *coefficient* of Paper.latticeCorrelation,
retaining its normalization, ordered field product and regulator. -/
def targetCoefficient {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (x : Fin k → Lattice N) : ℂ :=
  (a:ℂ)^(4*k) * expectation β c
    (fun U => (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod)

/-- Exact bare target correlation as a continuous linear map, at each
finite lattice. No bound uniform in N or a is implied. -/
def rawTargetCLM {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) : 𝓢(Fin k → Space, ℂ) →L[ℂ] ℂ :=
  finiteEvaluation (fun x : Fin k → Lattice N => fun j => position a (x j))
    (targetCoefficient a β c Z l)

theorem rawTargetCLM_apply {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (f : 𝓢(Fin k → Space, ℂ)) :
    rawTargetCLM (N:=N) a β c Z l f = latticeCorrelation (N:=N) a β c Z l f := by
  classical
  unfold rawTargetCLM finiteEvaluation
  change (∑ x : Fin k → Lattice N, targetCoefficient a β c Z l x * f (fun j => position a (x j))) = _
  unfold latticeCorrelation targetCoefficient
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The target's actual strict-time tests cannot distinguish two different
tempered extensions, even though they can identify the separated theory. -/
theorem targetTimeOrdered_contact_ambiguity {k : ℕ}
    (i j : Fin k) (hij : i < j) (z : Space)
    (T : 𝓢(Fin k → Space, ℂ) →L[ℂ] ℂ) (c : ℂ) (hc : c ≠ 0) :
    (∀ f : 𝓢(Fin k → Space, ℂ), Paper.TimeOrdered f →
      (T + c • Step16Contact.contactEvaluation (Step16Contact.diagonal (k:=k) z)) f = T f) ∧
    T + c • Step16Contact.contactEvaluation (Step16Contact.diagonal (k:=k) z) ≠ T := by
  rcases Step16Contact.strictTime_contact_ambiguity (fun x : Space => x 3) i j hij z T c hc with ⟨h, hne⟩
  exact ⟨fun f hf => h f hf.2, hne⟩

#print axioms rawTargetCLM_apply
#print axioms targetTimeOrdered_contact_ambiguity
end Step16Prep
