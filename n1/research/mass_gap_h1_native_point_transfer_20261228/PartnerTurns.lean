import D4Bridge.PartnerFlux

/-! The reduced stress is exactly the charge variation of the two curl terms. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {V T W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
    (R : RotationFields V) (F : RotationTests T)
    (φ ψ : T →ₗ[ℂ] V →ₗ[ℂ] W)
set_option maxHeartbeats 1900000 in
theorem partner_turns (χ : T →ₗ[ℂ] V →ₗ[ℂ] W)
    (cp : ∀ i h v, χ h (R.p i v) = -φ (F.p i h) v)
    (cd : ∀ i h v, χ h (R.d i v) = -φ (F.d i h) v) :
    R.reducedRow F φ 0 + R.reducedRow F φ 1 = partnerCurls R F (readVariation R χ) := by
  have d₀ := congrArg (χ (F.g (F.pf 1))) (d_with_partner R 0)
  have d₁ := congrArg (χ (F.g (F.pf 0))) (d_with_partner R 1)
  have p₀ := congrArg (χ (F.g (F.df 1))) (p_with_partner R 0)
  have p₁ := congrArg (χ (F.g (F.df 0))) (p_with_partner R 1)
  simp only [map_add,map_sub,map_smul,cd,cp,F.pg_one,F.pg_two,F.dg,F.pd,F.dd,F.pp,
    LinearMap.add_apply,LinearMap.sub_apply] at d₀ d₁ p₀ p₁
  simp only [RotationFields.reducedRow,partnerCurls,variation_read]
  linear_combination (norm := module) d₀ - d₁ - p₀ + p₁

#print axioms XuGap.NativeSchwartz.partner_turns
end XuGap.NativeSchwartz
