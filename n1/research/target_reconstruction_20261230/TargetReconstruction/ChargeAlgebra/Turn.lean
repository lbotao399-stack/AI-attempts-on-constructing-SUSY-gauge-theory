import TargetReconstruction.ChargeAlgebra.Domain

namespace TargetReconstruction.ChargeAlgebra
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-- The spatial Pauli matrices have zero trace and the time component has trace two. -/
theorem sigma_trace (p : Fin 4 → ℂ) :
    ∑ α, (2 * ∑ μ, sigma μ α α * p μ) = 4 * p 3 := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_four]
  change 2 * (0 * p 0 + 0 * p 1 + 1 * p 2 + 1 * p 3) +
    2 * (0 * p 0 + 0 * p 1 + (-1) * p 2 + 1 * p 3) = _
  ring

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H} {J : Fin 2 → V} {X : V} {Y : Fin 2 → Fin 2 → V}
  {e : ℂ} (W : Wightman o T) (D : ChargeData o T Q Qstar J X Y e)

include W

/-- The inverse Lorentz transformation supplies a preimage in the domain. -/
theorem preimage (A : SL2) (ψ : T.domain) :
    ∃ x : T.domain, T.poincare 0 A x = ψ := by
  refine ⟨⟨_, W.poincare_domain 0 A⁻¹ ψ ψ.property⟩, ?_⟩
  have h := W.poincare_mul 0 0 A A⁻¹
  simp [W.poincare_one] at h
  change ((T.poincare 0 A⁻¹).trans (T.poincare 0 A)) (ψ:T.H) = _
  rw [← h]
  rfl

include D

/-- The diagonal anticommutator transforms by a double sum on spinor indices. -/
theorem turn_form (A : SL2) (α : Fin 2) (x y ψ χ : T.domain)
    (hx : T.poincare 0 A x = ψ) (hy : T.poincare 0 A y = χ) :
    ⟪Qstar α x, Qstar α y⟫_ℂ + ⟪Q α x, Q α y⟫_ℂ =
      ∑ a, ∑ b, (A⁻¹).val α a * conj ((A⁻¹).val α b) *
        (⟪Qstar a ψ, Qstar b χ⟫_ℂ + ⟪Q b ψ, Q a χ⟫_ℂ) := by
  rw [← (T.poincare 0 A).inner_map_map (Qstar α x),
      ← (T.poincare 0 A).inner_map_map (Q α x),
      star_turn W D 0 A α x ψ hx, star_turn W D 0 A α y χ hy,
      D.covariant 0 A α x ψ hx, D.covariant 0 A α y χ hy]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_self_apply,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp only [mul_assoc]

/-- Polarizing the trace between transformed vectors recovers all entries of the algebra. -/
theorem from_trace (reg : Regular T) (hP : Polarize) (hM : MomentumTurn)
    (tr : ∀ x y : T.domain, ∑ α, (⟪Qstar α x, Qstar α y⟫_ℂ + ⟪Q α x, Q α y⟫_ℂ) =
      4 * ⟪(x:T.H), T.momentum 3 y⟫_ℂ)
    (α β : Fin 2) (ψ χ : T.domain) :
    ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
      2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ := by
  let F := fun a b => ⟪Qstar a ψ, Qstar b χ⟫_ℂ + ⟪Q b ψ, Q a χ⟫_ℂ -
    2 * ∑ μ, sigma μ a b * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ
  apply sub_eq_zero.mp
  refine hP F ?_ α β
  intro A
  obtain ⟨x,hx⟩ := preimage W A ψ
  obtain ⟨y,hy⟩ := preimage W A χ
  rw [← sub_self (4 * ⟪(x:T.H), T.momentum 3 y⟫_ℂ)]
  conv_rhs =>
    lhs; rw [← tr x y]
  conv_rhs =>
    rhs; rw [← sigma_trace (fun μ => ⟪(x:T.H), T.momentum μ y⟫_ℂ)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [turn_form W D A i x y ψ χ hx hy, hM V o T W reg A x y ψ χ hx hy i i]
  simp only [F, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm _ (2 : ℂ)]

end
end TargetReconstruction.ChargeAlgebra

