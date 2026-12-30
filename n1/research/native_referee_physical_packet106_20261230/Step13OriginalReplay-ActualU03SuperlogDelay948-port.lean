import XuGap.ActualU03RadiusBudget948
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual overlap D(v)=C/S_v where S_v=exp((log log v)^2).
One fixed large-reference delay pays the logarithmic budget at
every later reference. -/
noncomputable section
namespace XuGap.ActualU03SuperlogDelay948
open XuGap.ActualU03RadiusBudget948

def scaleS (v:ℝ):ℝ:=Real.exp ((Real.log (Real.log v))^2)
def correction (C v:ℝ):ℝ:=C/scaleS v

theorem explicit_delay (v ell C:ℝ) (hv:0<v) (he:0<ell) (_hC:0≤C) (hve:ell≤v)
    (hlog:2≤Real.log v) (hz:66≤Real.log (Real.log v))
    (hbig:400*C≤ell*Real.exp ((Real.log (Real.log v))^2/2)) :
    400*correction C v*(Z (v+ell))^32≤ell := by
  have lv:0<Real.log v:=by linarith
  have hL:Real.log (v+ell)≤Real.log (2*v):=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) hv.ne'] at hL
  have hl2:Real.log 2≤1:=by have e:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num); norm_num at e; exact e
  have hZ : Z (v+ell)≤2*Real.log v:=by unfold Z; linarith
  have hpos:0≤Z (v+ell):=by
    have h:=Real.log_le_log hv (by linarith : v≤v+ell)
    unfold Z
    linarith
  have hpow: (Z (v+ell))^32≤(2*Real.log v)^32:=pow_le_pow_left₀ hpos hZ _
  have heq:(2*Real.log v)^32=Real.exp (32*(Real.log 2+Real.log (Real.log v))) := by
    rw [←Real.log_mul (by norm_num) lv.ne']
    have e:=Real.exp_nat_mul (Real.log (2*Real.log v)) 32
    norm_num at e
    rw [Real.exp_log (by positivity)] at e
    exact e.symm
  have hsmall:32*(Real.log 2+Real.log (Real.log v))≤(Real.log (Real.log v))^2/2:=by
    nlinarith [sq_nonneg (Real.log (Real.log v)-66)]
  have hupper:(Z (v+ell))^32≤Real.exp ((Real.log (Real.log v))^2/2):=
    hpow.trans (heq ▸ Real.exp_le_exp.mpr hsmall)
  unfold correction scaleS
  rw [show 400*(C/Real.exp ((Real.log (Real.log v))^2))*(Z (v+ell))^32 =
    (400*C)*(Z (v+ell))^32/Real.exp ((Real.log (Real.log v))^2) by ring]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  calc
    _≤(ell*Real.exp ((Real.log (Real.log v))^2/2))*Real.exp ((Real.log (Real.log v))^2/2):=
      mul_le_mul hbig hupper (pow_nonneg hpos _) (by positivity)
    _=_ := by rw [mul_assoc,←Real.exp_add]; congr 2; ring

end XuGap.ActualU03SuperlogDelay948
end
#print axioms XuGap.ActualU03SuperlogDelay948.explicit_delay
