import PaperStep13RadiusAssembly
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The literal original Step(5) allows the polynomial
(1+log x)^.01 factor in its weak correction. The following proves the
same radius budget with even the stronger factor 1+log x. No use of
a sharper C/S bound is required for the actual fixed-ratio fit. -/
noncomputable section
open XuGap.ActualU03RadiusBudget948 XuGap.ActualU03SuperlogDelay948
namespace Paper.Step13PolynomialDelay

def polyCorrection (C x:ℝ):ℝ:=C*(Z x)/scaleS x

theorem literal_correction_le (C x:ℝ) (hC:0≤C) (hZ:1≤Z x) :
    C*(Z x)^((1:ℝ)/100)/scaleS x≤polyCorrection C x := by
  unfold polyCorrection
  apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ hC
  simpa using (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num : (1:ℝ)/100≤1))

theorem explicit_poly_delay (x ell C:ℝ) (hx:0<x) (he:0<ell) (_hC:0≤C) (hxe:ell≤x)
    (hlog:2≤Real.log x) (hz:68≤Real.log (Real.log x))
    (hbig:400*C≤ell*Real.exp ((Real.log (Real.log x))^2/2)) :
    400*polyCorrection C x*(Z (x+ell))^32≤ell := by
  have lv:0<Real.log x:=by linarith
  have hL:Real.log (x+ell)≤Real.log (2*x):=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) hx.ne'] at hL
  have hl2:Real.log 2≤1:=by have e:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num); norm_num at e; exact e
  have hZ:Z (x+ell)≤2*Real.log x:=by unfold Z; linarith
  have hZY:Z x≤Z (x+ell):=by unfold Z; gcongr; linarith
  have hpos:0≤Z x:=by unfold Z; linarith
  have hY:0≤Z (x+ell):=hpos.trans hZY
  have hp:(Z (x+ell))^33≤(2*Real.log x)^33:=pow_le_pow_left₀ hY hZ _
  have heq:(2*Real.log x)^33=Real.exp (33*(Real.log 2+Real.log (Real.log x))) := by
    rw [←Real.log_mul (by norm_num) lv.ne']
    have e:=Real.exp_nat_mul (Real.log (2*Real.log x)) 33
    norm_num at e
    rw [Real.exp_log (by positivity)] at e
    exact e.symm
  have hsmall:33*(Real.log 2+Real.log (Real.log x))≤(Real.log (Real.log x))^2/2:=by
    nlinarith [sq_nonneg (Real.log (Real.log x)-68)]
  have hupper:Z x*(Z (x+ell))^32≤Real.exp ((Real.log (Real.log x))^2/2):=by
    calc
      _≤Z (x+ell)*(Z (x+ell))^32:=mul_le_mul_of_nonneg_right hZY (pow_nonneg hY _)
      _=(Z (x+ell))^33:=by ring
      _≤_:=hp.trans (heq ▸ Real.exp_le_exp.mpr hsmall)
  unfold polyCorrection scaleS
  rw [show 400*(C*Z x/Real.exp ((Real.log (Real.log x))^2))*(Z (x+ell))^32 =
    (400*C)*(Z x*(Z (x+ell))^32)/Real.exp ((Real.log (Real.log x))^2) by ring]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  calc
    _≤(ell*Real.exp ((Real.log (Real.log x))^2/2))*Real.exp ((Real.log (Real.log x))^2/2):=
      mul_le_mul hbig hupper (by positivity) (by positivity)
    _=_ := by rw [mul_assoc,←Real.exp_add]; congr 2; ring

theorem actual_poly_radius_increment (x ell C:ℝ)
    (hx:0<x) (he:0<ell) (hC:0≤C) (hxe:ell≤x)
    (hZ:60*(2:ℝ)^29≤Z x)
    (hlog:2≤Real.log x) (hz:68≤Real.log (Real.log x))
    (hbig:400*C≤ell*Real.exp ((Real.log (Real.log x))^2/2)) :
    4*polyCorrection C x≤radius (x+ell)-radius x := by
  let b:=Z (x+ell)
  have hlog2:Real.log 2≤1:=by
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h
    exact h
  have hL:Real.log (x+ell)≤Real.log (2*x):=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) hx.ne'] at hL
  have hZclose:b≤2*Z x:=by dsimp [b,Z]; linarith
  have hbl:1≤b:=by
    dsimp [b,Z]
    linarith [Real.log_le_log hx (show x≤x+ell by linarith)]
  have hb:0<b:=by linarith
  have hd:0≤polyCorrection C x:=by
    unfold polyCorrection scaleS
    have hxZ:0≤Z x:=by unfold Z; linarith
    exact div_nonneg (mul_nonneg hC hxZ) (Real.exp_pos _).le
  have hdelay:=explicit_poly_delay x ell C hx he hC hxe hlog hz hbig
  change 400*polyCorrection C x*b^32≤ell at hdelay
  have hcoef:(8:ℝ)≤400*b^2:=by nlinarith only [hbl,sq_nonneg (b-1)]
  have h1:4*polyCorrection C x≤ell/(2*b^30):=by
    apply (le_div_iff₀ (by positivity : 0<2*b^30)).2
    calc
      _=8*(polyCorrection C x*b^30):=by ring
      _≤(400*b^2)*(polyCorrection C x*b^30):=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _=400*polyCorrection C x*b^32:=by ring
      _≤ell:=hdelay
  have hg:=Paper.Step13RadiusGrowth.radius_growth_adjacent x (x+ell) hx
    (by linarith) hZ hZclose
  change (x+ell-x)/(2*b^30)≤radius (x+ell)-radius x at hg
  rw [show x+ell-x=ell by ring] at hg
  exact h1.trans hg

end Paper.Step13PolynomialDelay
#print axioms Paper.Step13PolynomialDelay.literal_correction_le
#print axioms Paper.Step13PolynomialDelay.explicit_poly_delay
#print axioms Paper.Step13PolynomialDelay.actual_poly_radius_increment
