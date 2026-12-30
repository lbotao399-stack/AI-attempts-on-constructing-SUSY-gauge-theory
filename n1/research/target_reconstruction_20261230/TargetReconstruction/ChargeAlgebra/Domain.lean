import TargetReconstruction.ChargeAlgebra.Nodes

namespace TargetReconstruction.ChargeAlgebra
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H} {J : Fin 2 → V} {X : V} {Y : Fin 2 → Fin 2 → V}
  {e : ℂ} (W : Wightman o T) (D : ChargeData o T Q Qstar J X Y e)

include W

/-- Cyclicity implies density of the field domain. -/
theorem dense_domain : Dense (T.domain : Set T.H) := by
  apply W.cyclic.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  exact (T.word w ⟨T.vacuum,W.vacuum_mem⟩).property

include D

/-- The adjoint charges transform with conjugate coefficients. -/
theorem star_turn (a : Space) (A : SL2) (α : Fin 2) (ψ ψ' : T.domain)
    (hψ : T.poincare a A ψ = ψ') :
    T.poincare a A (Qstar α ψ) = ∑ β, conj ((A⁻¹).val α β) • Qstar β ψ' := by
  let U := T.poincare a A
  apply (U.surjective.denseRange.dense_image U.continuous (dense_domain W)).eq_of_inner_left ℂ
  rintro _ ⟨χ,hχ,rfl⟩
  let x : T.domain := ⟨χ,hχ⟩
  let y : T.domain := ⟨U χ,W.poincare_domain a A χ hχ⟩
  change ⟪U (Qstar α ψ), U (x:T.H)⟫_ℂ = ⟪_, (y:T.H)⟫_ℂ
  rw [U.inner_map_map, D.adjoint, ← U.inner_map_map (ψ:T.H) (Q α x)]
  change ⟪T.poincare a A ψ, T.poincare a A (Q α x)⟫_ℂ = _
  rw [hψ, D.covariant a A α x y rfl, inner_sum, sum_inner]
  simp only [inner_smul_right, inner_smul_left, starRingEnd_self_apply, D.adjoint]

omit W in
/-- The adjoint relation also holds with the two charges interchanged. -/
theorem adjoint_swap (α : Fin 2) (ψ χ : T.domain) :
    ⟪Q α ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Qstar α χ⟫_ℂ := by
  simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) (D.adjoint α χ ψ).symm

/-- Both charge families preserve the smooth domain. -/
theorem charge_mem (hD : ChargeDomain) (reg : Regular T) (α : Fin 2) (ψ : T.domain) :
    Q α ψ ∈ T.domain ∧ Qstar α ψ ∈ T.domain := by
  constructor
  · obtain ⟨L,hL,_⟩ := hD V o T W reg (Q α) (Qstar α) (D.adjoint α)
      (fun a x y h => by
        rw [D.covariant a 1 α x y h]
        simp [Matrix.one_apply, ite_smul])
    rw [← hL]
    exact (L ψ).property
  · obtain ⟨L,hL,_⟩ := hD V o T W reg (Qstar α) (Q α) (adjoint_swap D α)
      (fun a x y h => by
        rw [star_turn W D a 1 α x y h]
        simp [Matrix.one_apply, ite_smul, apply_ite])
    rw [← hL]
    exact (L ψ).property

end
end TargetReconstruction.ChargeAlgebra

