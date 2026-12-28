import XuGap.ActualNativeQOperatorReality
import XuGap.ActualNativeQColor
namespace XuGap.ActualNativeColorReality
noncomputable section
open scoped BigOperators InnerProductSpace
open XuGap.MagneticSpin947 XuGap.ActualNativeBandSpinReality XuGap.ActualNativeQOperatorReality
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift XuGap.ActualNativeBandSignHaar

def colorJ (v:SC):SC:= !₂[spinJ (v 0),spinJ (v 1),spinJ (v 2)]

theorem colorJ_apply (v:SC) (i:Fin 3):colorJ v i=spinJ (v i):=by
  fin_cases i <;> rfl

theorem colorJ_add (u v:SC):colorJ (u+v)=colorJ u+colorJ v:=by
  apply PiLp.ext
  intro i
  simp only [colorJ_apply,PiLp.add_apply,spinJ_add]

theorem colorJ_smul (c:ℂ) (u:SC):colorJ (c • u)=star c • colorJ u:=by
  apply PiLp.ext
  intro i
  simp only [colorJ_apply,PiLp.smul_apply,spinJ_smul]

theorem colorJ_sq (u:SC):colorJ (colorJ u)=-u:=by
  apply PiLp.ext
  intro i
  simp only [colorJ_apply,spinJ_sq,PiLp.neg_apply]

theorem colorJ_norm (u:SC):‖colorJ u‖=‖u‖:=by
  have hspin (v:Spin):‖spinJ v‖^2=‖v‖^2:=by
    have h:=congrArg Complex.re (spinJ_inner v v)
    rw [@norm_sq_eq_re_inner ℂ,@norm_sq_eq_re_inner ℂ]
    simpa using h
  have h:‖colorJ u‖^2=‖u‖^2:=by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    simp only [colorJ_apply,hspin]
  nlinarith [norm_nonneg (colorJ u),norm_nonneg u]

def colorJLinear:SC→ₗ[ℝ]SC where
  toFun:=colorJ
  map_add':=colorJ_add
  map_smul' c u:=by
    change colorJ ((c:ℂ) • u)=(c:ℂ) • colorJ u
    rw [colorJ_smul,Complex.star_def,Complex.conj_ofReal]

def colorJReal:SC→L[ℝ]SC:=
  colorJLinear.mkContinuous 1 (by intro u; change ‖colorJ u‖≤_; rw [colorJ_norm,one_mul])

theorem colorJReal_apply (u:SC):colorJReal u=colorJ u:=rfl

theorem QColor_spinJ (k:ℕ) (r:HIndex) (u:SC):
    colorJ (QColor k r u)=QColor k r (colorJ u):=by
  apply PiLp.ext
  intro i
  simp only [colorJ_apply,QColor,spinLift_apply,QOp_spinJ]

theorem colorLift_spinJ (B:Matrix (Fin 3) (Fin 3) ℂ)
    (hB:∀ i j,star (B i j)=B i j) (u:SC):
    colorJ (colorLift B u)=colorLift B (colorJ u):=by
  apply PiLp.ext
  intro i
  simp only [colorJ_apply,colorLift_apply,spinJ_sum_actual,spinJ_smul,hB]

end
end XuGap.ActualNativeColorReality
#print axioms XuGap.ActualNativeColorReality.colorJ_apply
#print axioms XuGap.ActualNativeColorReality.colorJ_add
#print axioms XuGap.ActualNativeColorReality.colorJ_smul
#print axioms XuGap.ActualNativeColorReality.colorJ_sq
#print axioms XuGap.ActualNativeColorReality.colorJ_norm
#print axioms XuGap.ActualNativeColorReality.colorJReal_apply
#print axioms XuGap.ActualNativeColorReality.QColor_spinJ
#print axioms XuGap.ActualNativeColorReality.colorLift_spinJ
