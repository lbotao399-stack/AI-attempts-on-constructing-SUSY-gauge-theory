import TargetReconstruction.ChargeAlgebra.Numbers
import TargetReconstruction.ChargeAlgebra.Domain

namespace TargetReconstruction.ChargeAlgebra
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H} {J : Fin 2 → V} {X : V} {Y : Fin 2 → Fin 2 → V}
  {e : ℂ} (W : Wightman o T) (D : ChargeData o T Q Qstar J X Y e)

include W D

/-- The adjoint current converges to the adjoint charge between domain vectors. -/
theorem adjoint_limit (α : Fin 2) {h : ℕ → Test} (hh : IsBallAverage h) (ψ χ : T.domain) :
    Tendsto (fun R => ⟪(ψ:T.H), T.field (o.star (J α)) (h R) χ⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H), Qstar α χ⟫_ℂ) := by
  rw [← adjoint_swap D α ψ χ]
  refine (current_left W D α hh ψ χ).congr' (Eventually.of_forall fun R => ?_)
  exact W.adjoint _ _ _ _ _ (real_average hh R)

/-- The adjoint current converges in the first slot as well. -/
theorem adjoint_left (α : Fin 2) {h : ℕ → Test} (hh : IsBallAverage h) (ψ χ : T.domain) :
    Tendsto (fun R => ⟪(T.field (o.star (J α)) (h R) ψ : T.H), χ⟫_ℂ)
      atTop (𝓝 ⟪Qstar α ψ, (χ:T.H)⟫_ℂ) := by
  simpa only [← starRingEnd_apply, inner_conj_symm] using (adjoint_limit W D α hh χ ψ).star

variable (hD : ChargeDomain) (reg : Regular T)
include hD reg

/-- The action on the adjoint current converges to the trace of the anticommutator. -/
theorem action_limit {h : ℕ → Test} (hh : IsBallAverage h) (ψ χ : T.domain) :
    Tendsto (fun R => ⟪(ψ:T.H), T.field X (h R) χ⟫_ℂ + e * (∫ x, h R x) * ⟪(ψ:T.H), χ⟫_ℂ)
      atTop (𝓝 (∑ α, (⟪Qstar α ψ, Qstar α χ⟫_ℂ + ⟪Q α ψ, Q α χ⟫_ℂ))) := by
  simp_rw [← fun R => D.action (h R) (h R) ψ χ (real_average hh R)]
  apply tendsto_finsetSum
  intro α _
  exact (adjoint_limit W D α hh ⟨_, (charge_mem W D hD reg α ψ).2⟩ χ).add
    (current_left W D α hh ψ ⟨_, (charge_mem W D hD reg α χ).1⟩)

/-- The energy limit and the vacuum matrix element eliminate the scalar term. -/
theorem trace_identity (ψ χ : T.domain) :
    ∑ α, (⟪Qstar α ψ, Qstar α χ⟫_ℂ + ⟪Q α ψ, Q α χ⟫_ℂ) =
      4 * ⟪(ψ:T.H), T.momentum 3 χ⟫_ℂ := by
  obtain ⟨h,hh,hX⟩ := D.energy
  let Ω : T.domain := ⟨_,W.vacuum_mem⟩
  have hΩ : ⟪(Ω:T.H), Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [Ω, W.vacuum_unit]
  have hn := (action_limit W D hD reg hh Ω Ω).sub (hX Ω Ω)
  simp only [hΩ, mul_one, add_sub_cancel_left] at hn
  have hl := action_limit W D hD reg hh ψ χ
  simp only [number_zero hh hn, zero_mul, add_zero] at hl
  exact tendsto_nhds_unique hl (hX ψ χ)

/-- Vanishing flux forces the anticommutator of two charges to vanish. -/
theorem zero_identity (α β : Fin 2) (ψ χ : T.domain) :
    ⟪Qstar α ψ, Q β χ⟫_ℂ + ⟪Qstar β ψ, Q α χ⟫_ℂ = 0 := by
  obtain ⟨h,hh,hY⟩ := D.flux_zero α β
  have hl := (current_limit W D β hh ⟨_, (charge_mem W D hD reg α ψ).2⟩ χ).add
    (adjoint_left W D β hh ψ ⟨_, (charge_mem W D hD reg α χ).1⟩)
  refine tendsto_nhds_unique (hl.congr' ?_) (hY ψ χ)
  exact Eventually.of_forall fun R => D.action_zero α β (h R) (h R) ψ χ (real_average hh R)

end
end TargetReconstruction.ChargeAlgebra

