import CentralLaw
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Set MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
namespace DotD12CentralVectors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

/-- Only the commutation at Ω is needed. The word may be unbounded;
the actual domain membership is a separate input to this identity. -/
theorem vector_word (Ω : H) (Z : H →L[ℂ] H) (A : H → H)
    (hZ : IsSelfAdjoint Z) (hAZ : A (Z Ω) = Z (A Ω)) :
    ⟪Z Ω, A (Z Ω)⟫_ℂ = ⟪Ω, Z (Z (A Ω))⟫_ℂ := by
  rw [hAZ, ← Z.adjoint_inner_right, hZ.adjoint_eq]

theorem vector_norm (Ω : H) (Z : H →L[ℂ] H)
    (hZ : IsSelfAdjoint Z) (hread : ⟪Ω, Z (Z Ω)⟫_ℂ = 1) :
    ‖Z Ω‖ = 1 := by
  have h : ⟪Z Ω, Z Ω⟫_ℂ = 1 := by
    rw [← Z.adjoint_inner_right, hZ.adjoint_eq, hread]
  have heq := congrArg (RCLike.re (K := ℂ)) h
  rw [inner_self_eq_norm_sq] at heq
  simp only [RCLike.one_re] at heq
  nlinarith [norm_nonneg (Z Ω)]

theorem vector_invariant {T : Type*} (Ω : H) (Z : H →L[ℂ] H)
    (U : T → H →L[ℂ] H) (hΩ : ∀ t, U t Ω = Ω)
    (hcomm : ∀ t, U t (Z Ω) = Z (U t Ω)) :
    ∀ t, U t (Z Ω) = Z Ω := by
  intro t
  rw [hcomm, hΩ]

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]

/-- Under the original central-extension laws (selfadjoint square root,
commutation on the physical vacuum, and the diagonal integral reading),
derive unit invariant vector states with the selected word limits.
The hypotheses expose exactly the physical representation still needed. -/
theorem selected_vector_expectations {T : Type*}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → Y) (G : Set X) (words : ℕ → Y → ℂ) (coords : ℕ → Y → ℝ)
    (s : DotD12Assembly.Selected μ F G words coords)
    (hF : Measurable F) (hw : ∀ j, Measurable (words j))
    (Ω : H) (Z : ℕ → H →L[ℂ] H) (A : ℕ → H → H) (U : T → H →L[ℂ] H)
    (hZ : ∀ n, IsSelfAdjoint (Z n))
    (hΩ : ∀ t, U t Ω = Ω)
    (hcomm : ∀ n t, U t (Z n Ω) = Z n (U t Ω))
    (hword : ∀ n j, A j (Z n Ω) = Z n (A j Ω))
    (hunit : ∀ n, ⟪Ω, Z n (Z n Ω)⟫_ℂ = 1)
    (hread : ∀ n j, ⟪Ω, Z n (Z n (A j Ω))⟫_ℂ =
      ∫ x, words j (F x) ∂μ.withDensity
        (DotD12CentralLaw.density μ F
          (Metric.ball s.point (DotD12Assembly.radius n) ∩ s.Kcore))) :
    (∀ n, ‖Z n Ω‖ = 1) ∧ (∀ n t, U t (Z n Ω) = Z n Ω) ∧
    ∀ j, Tendsto (fun n => ⟪Z n Ω, A j (Z n Ω)⟫_ℂ) atTop (𝓝 (words j s.point)) := by
  refine ⟨fun n => vector_norm Ω (Z n) (hZ n) (hunit n),
    fun n => vector_invariant Ω (Z n) U hΩ (hcomm n), ?_⟩
  intro j
  have h := (DotD12CentralLaw.selected_original_laws μ F G words coords s hF hw).2 j
  convert h using 1
  funext n
  exact (vector_word Ω (Z n) (A j) (hZ n) (hword n j)).trans (hread n j)

end DotD12CentralVectors
#print axioms DotD12CentralVectors.vector_word
#print axioms DotD12CentralVectors.vector_norm
#print axioms DotD12CentralVectors.vector_invariant
#print axioms DotD12CentralVectors.selected_vector_expectations
