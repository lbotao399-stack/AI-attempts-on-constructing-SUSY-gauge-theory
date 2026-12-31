import Mathlib

/-! # The square root of a positive operator is a limit of polynomials

Mathlib only. `exists_root`: a positive operator `A` on a complex Hilbert space has a selfadjoint square root in the closure of the real polynomials in `A`.
So the root has every closed property that all polynomials in `A` have. -/

noncomputable section

open scoped InnerProductSpace

open Polynomial Set

namespace SectorRoot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_root {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    ∃ R : H →L[ℂ] H, IsSelfAdjoint R ∧ R * R = A ∧ R ∈ closure (Algebra.adjoin ℝ {A} : Set (H →L[ℂ] H)) := by
  have sa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  have c : ContinuousOn Real.sqrt (spectrum ℝ A) := Real.continuous_sqrt.continuousOn
  refine ⟨cfc Real.sqrt A, cfc_predicate _ _, ?_, ?_⟩
  · rw [← cfc_mul Real.sqrt Real.sqrt A c c]
    refine (cfc_congr fun x hx => ?_).trans (cfc_id' ℝ A)
    exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA hx)
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-‖A‖) ‖A‖ Real.sqrt Real.continuous_sqrt.continuousOn (ε / 2) (half_pos hε)
    refine ⟨aeval A p, ?_, ?_⟩
    · exact aeval_mem_adjoin_singleton ℝ A
    · have cp : ContinuousOn (fun x => p.eval x) (spectrum ℝ A) := p.continuous.continuousOn
      rw [dist_comm, dist_eq_norm, ← cfc_polynomial p A, ← cfc_sub (fun x => p.eval x) Real.sqrt A cp c]
      refine (norm_cfc_le (half_pos hε).le fun x hx => ?_).trans_lt (half_lt_self hε)
      have := IsometricContinuousFunctionalCalculus.norm_spectrum_le A hx
      rw [Real.norm_eq_abs, abs_le] at this
      exact (hp x this).le

end SectorRoot
