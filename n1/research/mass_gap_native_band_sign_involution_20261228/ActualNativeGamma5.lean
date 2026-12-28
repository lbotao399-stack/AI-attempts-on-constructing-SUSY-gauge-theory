import XuGap.MagneticDiracSpinEnergy947
import XuGap.MagneticGammaHermitian947
namespace XuGap.ActualNativeBandInvolution
noncomputable section
open scoped BigOperators InnerProductSpace
open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947

/-- Literal donor gamma product in Landau spin coordinates. -/
def gamma5 : Spin→L[ℂ]Spin:=gammaCLM 0 * gammaCLM 1 * gammaCLM 2 * gammaCLM 3

theorem gamma5_apply (v:Spin):gamma5 v=chirality v:=by
  rfl

theorem gamma5_explicit (v:Spin):gamma5 v= !₂[-v 0,v 1,v 2,-v 3]:=by
  rw [gamma5_apply,XuGap.MagneticDiracSpinEnergy947.chirality_slots]

theorem gamma5_square (v:Spin):gamma5 (gamma5 v)=v:=by
  rw [gamma5_explicit,gamma5_explicit]
  apply PiLp.ext
  intro i
  fin_cases i
  · change -(-v 0)=v 0
    simp
  · rfl
  · rfl
  · change -(-v 3)=v 3
    simp

theorem gamma5_norm (v:Spin):‖gamma5 v‖=‖v‖:=by
  change ‖gammaCLM 0 (gammaCLM 1 (gammaCLM 2 (gammaCLM 3 v)))‖=‖v‖
  simp only [gammaCLM_apply,gamma_norm]

def gamma5LI : Spin→ₗᵢ[ℂ]Spin where
  toLinearMap:=gamma5.toLinearMap
  norm_map':=gamma5_norm

theorem gamma5_hermitian (v w:Spin):⟪gamma5 v,w⟫_ℂ=⟪v,gamma5 w⟫_ℂ:=by
  calc
    _ = ⟪gamma5 v,gamma5 (gamma5 w)⟫_ℂ :=by rw [gamma5_square]
    _ = _ := gamma5LI.inner_map_map _ _

theorem gamma5_anti (i:Fin 4) (v:Spin):gamma5 (gamma i v)=-(gamma i (gamma5 v)):=by
  rw [gamma5_explicit,gamma5_explicit]
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j
  · change -(v 2)=-(v 2)
    rfl
  · change v 3=-(-(v 3))
    simp
  · change v 0=-(-(v 0))
    simp
  · change -(v 1)=-(v 1)
    rfl
  · change -(-Complex.I*v 2)=-(-Complex.I*v 2)
    rfl
  · change -Complex.I*v 3=-(-Complex.I*(-v 3))
    ring
  · change Complex.I*v 0=-(Complex.I*(-v 0))
    ring
  · change -(Complex.I*v 1)=-(Complex.I*v 1)
    rfl
  · change -(v 1)=-(v 1)
    rfl
  · change v 0=-(-(v 0))
    simp
  · change -(v 3)=-(-(-v 3))
    simp
  · change -(-(v 2))=-(-(v 2))
    rfl
  · change -(-Complex.I*v 1)=-(-Complex.I*v 1)
    rfl
  · change Complex.I*v 0=-(Complex.I*(-v 0))
    ring
  · change Complex.I*v 3=-(Complex.I*(-v 3))
    ring
  · change -(-Complex.I*v 2)=-(-Complex.I*v 2)
    rfl

theorem gamma5_norm_le : ‖gamma5‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [one_mul,gamma5_norm]
end
end XuGap.ActualNativeBandInvolution
#print axioms XuGap.ActualNativeBandInvolution.gamma5_explicit
#print axioms XuGap.ActualNativeBandInvolution.gamma5_apply
#print axioms XuGap.ActualNativeBandInvolution.gamma5_square
#print axioms XuGap.ActualNativeBandInvolution.gamma5_hermitian
#print axioms XuGap.ActualNativeBandInvolution.gamma5_anti
#print axioms XuGap.ActualNativeBandInvolution.gamma5_norm_le
