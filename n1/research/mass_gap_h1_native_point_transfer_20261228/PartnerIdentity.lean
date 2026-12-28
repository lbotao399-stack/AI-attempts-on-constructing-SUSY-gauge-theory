import D4Bridge.PartnerRows
import D4Bridge.PartnerTurns

/-! The full flux, before quotienting, is the dotted variation of one explicit insertion. Only the undifferentiated and radius-weighted readouts occur on the right. -/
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
theorem partner_identity (χ : T →ₗ[ℂ] V →ₗ[ℂ] W)
    (cp : ∀ i h v, χ h (R.p i v) = -φ (F.p i h) v)
    (cd : ∀ i h v, χ h (R.d i v) = -φ (F.d i h) v) :
    R.flux F φ = partnerFlux R F (readVariation R φ) (readVariation R χ) := by
  rw [partner_rows R F φ ψ hp hd,partner_turns R F φ χ cp cd,add_comm]
  rfl

theorem partner_transport {U : Type} [AddCommGroup U] [Module ℂ U]
    (a : T →ₗ[ℂ] V →ₗ[ℂ] U) (b : T →ₗ[ℂ] V →ₗ[ℂ] U) (M : W →ₗ[ℂ] U)
    (ha : ∀ h v, a h v = M (φ h v)) (hb : ∀ h v, b h v = M (ψ h v)) :
    partnerFlux R F a b = M (partnerFlux R F φ ψ) := by
  simp only [partnerFlux,partnerRow,partnerCurls,ha,hb,map_sub,map_add,map_neg]

#print axioms XuGap.NativeSchwartz.partner_identity
#print axioms XuGap.NativeSchwartz.partner_transport
end XuGap.NativeSchwartz
