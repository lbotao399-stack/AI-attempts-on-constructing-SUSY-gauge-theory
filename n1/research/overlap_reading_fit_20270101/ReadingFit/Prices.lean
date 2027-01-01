import ReadingFit.Equation

/-! One relative margin per computed block. The error is measured after multiplication by the scale, before taking the inverse. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℂ (V n)]
  [∀ n, FiniteDimensional ℂ (V n)] {X : Type} [AddCommGroup X] [Module ℂ X]
  (T : Tests X V) (B : Family V X) {s : ℕ}

def closeBlock {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (M : Module.End ℂ Y) :=
  ∃ (H : Module.End ℂ Y) (a : ℂ) (C ε : ℝ), 0 ≤ C ∧ C*ε ≤ 1/2 ∧
    (∀ v, ‖v‖ ≤ C * ‖H v‖) ∧ (∀ v, ‖a • M v - H v‖ ≤ ε * ‖v‖)

def Tests.estimates (s : ℕ) :=
  ∀ k, k < s → closeBlock (T.diagonal (T.build B k) (k+1) (B (k+1)))

theorem Tests.success (h : T.estimates B s) : T.works B s := by
  intro k e
  obtain ⟨H,a,C,ε,u,z,f,g⟩ := h k e
  exact isomorphism u f g z

omit [∀ n, FiniteDimensional ℂ (V n)] in
theorem Tests.at_scale {k : ℕ} (u : Bijective (T.diagonal (T.build B k) (k+1) (B (k+1))))
    {H : Module.End ℂ (V (k+1))} {a : ℂ} {C ε : ℝ} (hc : 0 ≤ C)
    (p : ∀ x, ‖x‖ ≤ C * ‖H x‖) (v : C * ε ≤ 1/2)
    (h : ∀ x, ‖a • T.diagonal (T.build B k) (k+1) (B (k+1)) x - H x‖ ≤ ε * ‖x‖)
    (z : V (k+1)) :
    ‖(LinearEquiv.ofBijective _ u).symm z‖ ≤ 2 * C * ‖a‖ * ‖z‖ := by
  let e := LinearEquiv.ofBijective _ u
  have r := bounded_inverse hc p h v (e.symm z)
  rwa [show T.diagonal (T.build B k) (k+1) (B (k+1)) (e.symm z) = z from e.apply_symm_apply z] at r

end ReadingFit

#print axioms ReadingFit.Tests.success
#print axioms ReadingFit.Tests.at_scale
