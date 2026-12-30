import TargetReconstruction.ChargeAlgebra.Trace
import TargetReconstruction.ChargeAlgebra.Turn

namespace TargetReconstruction
open Complex Paper ChargeAlgebra
open scoped InnerProductSpace

/-- The diagonal algebra forces both charges to annihilate the invariant vacuum. -/
theorem ChargeAlgebra.vacuum_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    {o : Ops V} {T : Theory V} (W : Wightman o T) (α : Fin 2) (Ω : T.domain)
    (hΩ : (Ω:T.H) = T.vacuum) {u v : T.H}
    (h : ⟪v, v⟫_ℂ + ⟪u, u⟫_ℂ = 2 * ∑ μ, sigma μ α α * ⟪(Ω:T.H), T.momentum μ Ω⟫_ℂ) :
    u = 0 ∧ v = 0 := by
  have hP (μ : Fin 4) : T.momentum μ Ω = 0 := by
    simp [Theory.momentum, hΩ, W.vacuum_invariant]
  simp only [hP, inner_zero_right, mul_zero, Finset.sum_const_zero] at h
  have hsq : ‖v‖^2 + ‖u‖^2 = 0 := by
    simpa only [map_add, map_zero, inner_self_eq_norm_sq] using
      congrArg (fun z : ℂ => RCLike.re z) h
  constructor <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖u‖]

/-- The domain theorem, polarization and momentum covariance imply the full charge algebra. -/
theorem chargeAlgebra_of (hD : ChargeDomain) (hP : Polarize) (hM : MomentumTurn) : ChargeAlgebra := by
  intro V _ _ o T W reg Q Qstar J X Y e D
  have h := from_trace W D reg hP hM (trace_identity W D hD reg)
  refine ⟨h, zero_identity W D hD reg, ?_⟩
  intro α Ω hΩ
  exact vacuum_zero W α Ω hΩ (h α α Ω Ω)

end TargetReconstruction
