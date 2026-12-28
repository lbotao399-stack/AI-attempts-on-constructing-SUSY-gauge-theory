import D4Bridge.FluxPartners
import D4Bridge.CurlPartners

/-! The explicit odd insertion from the mixed and lower blocks and the two curls. The curl terms use the reading multiplied by the radius. -/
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
def partnerRow (i : Fin 2) : W :=
  -(φ (F.ξ₁ i (F.pf 1)) (partnerMixed R i 0) - φ (F.ξ₁ i (F.pf 0)) (partnerMixed R i 1)) +
  (φ (F.ξ₂ i (F.df 1)) (partnerMixed R 0 i) - φ (F.ξ₂ i (F.df 0)) (partnerMixed R 1 i)) -
  (φ (F.ξ₂ i (F.pf 1)) (partnerLower R i 0) - φ (F.ξ₂ i (F.pf 0)) (partnerLower R i 1))

def partnerCurls : W :=
  φ (F.g (F.pf 1)) (partnerD R 0) - φ (F.g (F.pf 0)) (partnerD R 1) -
    φ (F.g (F.df 1)) (partnerP R 0) + φ (F.g (F.df 0)) (partnerP R 1)

def partnerFlux : W := partnerRow R F φ 0 + partnerRow R F φ 1 + partnerCurls R F ψ

def readVariation : T →ₗ[ℂ] V →ₗ[ℂ] W :=
  LinearMap.mk₂ ℂ (fun h v => φ h (R.q v))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem variation_read (h : T) (v : V) : readVariation R φ h v = φ h (R.q v) := rfl

#print axioms XuGap.NativeSchwartz.partnerRow
#print axioms XuGap.NativeSchwartz.partnerCurls
#print axioms XuGap.NativeSchwartz.partnerFlux
#print axioms XuGap.NativeSchwartz.readVariation
#print axioms XuGap.NativeSchwartz.variation_read
end XuGap.NativeSchwartz
