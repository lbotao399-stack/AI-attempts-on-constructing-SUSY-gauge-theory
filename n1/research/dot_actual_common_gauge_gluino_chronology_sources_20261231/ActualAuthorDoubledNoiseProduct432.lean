import YM.RG.Block
import Mathlib.Tactic.Group

/-! Literal selected author block-noise product and one two-half-link
relative product. It is on the actual StepData kernel, with no
substituted independent approximation. Source-only native candidate. -/
noncomputable section
namespace YM.RG
open MeasureTheory Lattice Wilson
open scoped BigOperators

variable {c f : Side} {G : Gauge} (S : StepData c f)

/-- For a fixed actual predictor field, all residual bond tests factor
under the literal physical product Haar normalized noise density. -/
theorem actualAuthorBlockResidualProductIntegral432
    (β : ℝ) (Q : Config G c) (A : Edge (Site c) → G.El → ℝ) :
    (∫ V : Config G c, S.noise β Q V *
      (∏ e : Edge (Site c), A e (V e * (Q e)⁻¹)) ∂prior G c) =
    ∏ e : Edge (Site c), ∫ z : G.El,
      (S.penaltyZ β G)⁻¹ * S.penaltyWeight β z * A e z ∂G.probHaar := by
  classical
  unfold StepData.noise prior
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun (e : Edge (Site c)) u =>
    (S.penaltyZ β G)⁻¹ * S.penaltyWeight β (u * (Q e)⁻¹) *
    A e (u * (Q e)⁻¹))]
  apply Finset.prod_congr rfl
  intro e _
  exact (measurePreserving_mul_right G.probHaar (Q e)⁻¹).integral_comp
    ((Homeomorph.mulRight (Q e)⁻¹).measurableEmbedding)
    (fun z => (S.penaltyZ β G)⁻¹ * S.penaltyWeight β z * A e z)

/-- Exact retained two-link residual at fixed actual predictor.
Conjugation of the second independent noise is necessary. -/
theorem actualAuthorRetainedTwoLinkResidual432
    (Q V : Config G c) (e e' : Edge (Site c)) :
    V e * V e' * (Q e * Q e')⁻¹ =
      (V e * (Q e)⁻¹) *
        (Q e * (V e' * (Q e')⁻¹) * (Q e)⁻¹) := by
  group

end YM.RG
#print axioms YM.RG.actualAuthorBlockResidualProductIntegral432
#print axioms YM.RG.actualAuthorRetainedTwoLinkResidual432
