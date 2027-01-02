import ExactContacts.RadialPrice

/-!
# Holomorphic determinant in the full matrix argument
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm

theorem det_differentiable {I : Type} [Fintype I] [DecidableEq I] :
    Differentiable ℂ (fun M : Matrix I I ℂ => M.det) := by
  classical
  intro M
  have q (σ : Equiv.Perm I) (s : Finset I) :
      DifferentiableAt ℂ (fun A : Matrix I I ℂ => ∏ i ∈ s, A (σ i) i) M := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
    | @insert i s h ih =>
      simp only [Finset.prod_insert h]
      exact (Matrix.entryLinearMap ℂ ℂ (σ i) i).toContinuousLinearMap.differentiableAt.mul ih
  simp only [Matrix.det_apply']
  exact DifferentiableAt.sum fun σ _ => (differentiableAt_const _).mul (q σ _)

end ExactContacts.Radial
