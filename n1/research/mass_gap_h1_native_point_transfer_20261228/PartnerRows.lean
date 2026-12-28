import D4Bridge.PartnerFlux

/-! Reduce the full stress row without annihilating charge variations. -/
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
    (hp : ∀ i h v, φ h (R.p i v) = -ψ (F.p i h) v)
    (hd : ∀ i h v, φ h (R.d i v) = -ψ (F.d i h) v)
include hp hd in
set_option maxHeartbeats 4800000 in
theorem partner_rows :
    R.flux F φ = R.reducedRow F φ 0 + R.reducedRow F φ 1 +
      (partnerRow R F (readVariation R φ) 0 + partnerRow R F (readVariation R φ) 1) := by
  simp only [RotationFields.flux,RotationFields.fluxRow,RotationFields.reducedRow,
    partnerRow,variation_read,R.pp_block,pm_with_partner,mm_with_partner]
  simp only [RotationFields.L, RotationFields.v₀, map_add,map_sub,map_smul,hp,hd,
    F.p_z_velocity, F.p_y_velocity, F.d_z_velocity, F.d_y_velocity,F.pd,F.pp,F.dd,
    LinearMap.add_apply,LinearMap.smul_apply,eq_neg_of_add_eq_zero_left F.traceless]
  simp only [spinEpsilon,if_true,show (0 : Fin 2) ≠ 1 by decide,show (1 : Fin 2) ≠ 0 by decide,
    if_false,smul_zero,zero_smul]
  module

#print axioms XuGap.NativeSchwartz.partner_rows
end XuGap.NativeSchwartz
