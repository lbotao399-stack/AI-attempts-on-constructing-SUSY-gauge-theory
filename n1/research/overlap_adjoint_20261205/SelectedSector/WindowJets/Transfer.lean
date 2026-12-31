import WindowJets.Equality

/-! Transfer integration, the two signed series and the moving derivative from any locally identical coefficients to the original physical matrix and offset. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open HeldChart ActualFiniteSU2OverlapU01 MeasureTheory Matrix Filter Topology
open MagneticGrid
variable {I X E : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (order : X × Fin 3 ≃ I)
    (s : Finset X) (u : E) (links : E → X → SU2)
    {a b : E → X → Fin 3 → ℝ} {A B : E → Matrix I I ℝ} (β : ℂ) (g : ℝ)
    {chart : Set (I → ℝ)} (f : chart → E → (I → ℝ) → ℂ)
    (eq : a =ᶠ[𝓝 u] b) (same : A =ᶠ[𝓝 u] B)

variable {T : Type} {P : T → Type} (L : ∀ i, Finset (P i)) (c : T → ℂ)
    (h : ∀ i, P i → chart → E → (I → ℝ) → ℂ) (v : Fin 1 → E)


def Reading (a : E → X → Fin 3 → ℝ) (A : E → Matrix I I ℝ)
    (h : ∀ i, P i → chart → E → (I → ℝ) → ℂ) (v : Fin 1 → E) : Prop :=
  let F := fun i p => fixedLaw order s u links a A β g (h i p)
  (∀ᶠ w in 𝓝 u, ∀ i p, IntegrableOn
    (fun y => originalJoinedDensity944 (A w)⁻¹ β y * live order s u links a g (h i p) w y)
      (observed order s u links a g chart w)) ∧
  Summable (value order s u links a A β L c h g u) ∧
  Summable (jets u A β L c F v u) ∧
  HasDerivAt (fun x : ℝ => ∑' i, value order s u links a A β L c h g (u + x • v 0) i)
    (∑' i, jets u A β L c F v u i) 0

omit [Fintype X] in
include eq same in
theorem transfer (p : Reading order s u links β g L c a A h v) :
    Reading order s u links β g L c b B h v := by
  obtain ⟨r,q,j,d⟩ := p
  have e := local_value order s u links β g eq same L c h
  have e' := local_jets order s u links β g eq same L c h v
  rw [e.eq_of_nhds] at q
  rw [e'] at j d
  refine ⟨?_,q,j,d.congr_of_eventuallyEq ?_⟩
  · filter_upwards [r,observation (chart := chart) order s u links g eq,same] with w hw ho h₀ i t
    simpa only [h₀,ho.1,ho.2] using hw i t
  have t : Tendsto (fun x : ℝ => u + x • v 0) (𝓝 0) (𝓝 u) := by
    have z : Continuous (fun x : ℝ => u + x • v 0) := by fun_prop
    simpa only [zero_smul,add_zero] using z.tendsto 0
  filter_upwards [t.eventually e] with x hx
  simp only [hx]

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Reading
#print axioms XuGap.WindowJets.transfer
