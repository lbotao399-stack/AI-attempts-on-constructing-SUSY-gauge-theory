import ActualOldNativeLiteralHaarGaussianScalar432
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Numerical delay receipt for the original fixed-L owner
ancillary loss, not a generic per-row smallness assumption.
The actual scale table gives x=log(1/g), r≤R0 x² and
S_*=t/g≥cS exp((log x)²/4) for large x. Source-only. -/
noncomputable section
namespace XuGap

theorem actualOldOwnerLogSquareGrowth432 (x:ℝ)(hx:1≤x)
    (hlog:20≤Real.log x):
    x^10≤Real.exp ((Real.log x)^2/2):=by
  have hx0:0<x:=by linarith
  have he:Real.exp (10*Real.log x)=x^10:=by
    rw [show (10:ℝ)=((10:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hx0]
  rw [←he]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (show 0≤Real.log x by linarith)]

theorem actualOldOwnerActualScaleAbsorb432
    (x S c cS C:ℝ)(hx:1≤x)(hc:0<c)(hcS:0<cS)(hC:0≤C)
    (hlog:20≤Real.log x)(hSize:4*C/(c*cS^2)≤x)
    (hS:cS*Real.exp ((Real.log x)^2/4)≤S):
    C*x^9≤c*S^2/4:=by
  have hS0:0≤S:=(mul_pos hcS (Real.exp_pos _)).le.trans hS
  have hsq:cS^2*Real.exp ((Real.log x)^2/2)≤S^2:=by
    have h:=pow_le_pow_left₀ (mul_nonneg hcS.le (Real.exp_pos _).le) hS 2
    rw [mul_pow,←Real.exp_nat_mul] at h
    have he : (2:ℝ) * ((Real.log x)^2/4) = (Real.log x)^2/2 := by ring
    norm_num only [Nat.cast_ofNat] at h
    rw [he] at h
    exact h
  have hg:=actualOldOwnerLogSquareGrowth432 x hx hlog
  have hcoef:4*C≤c*cS^2*x:=by
    simpa only [mul_comm x] using (div_le_iff₀ (mul_pos hc (sq_pos_of_pos hcS))).mp hSize
  calc
    _≤c*cS^2*x^10/4:=by
      have h:=mul_le_mul_of_nonneg_right hcoef (show 0≤x^9 by positivity)
      nlinarith [show x^10=x*x^9 by ring]
    _≤c*(cS^2*Real.exp ((Real.log x)^2/2))/4:=by
      have hh := mul_le_mul_of_nonneg_left hg (show 0≤c*cS^2 by positivity)
      linarith
    _≤_:=by gcongr

/-- Counts of actual frozen and paired blocks and likelihood rows
are bounded separately by constants times x^8 (4D r~x²). Their
one common ancillary exponent is then ≤ C*x^9. -/
theorem actualOldOwnerAncillaryPolynomial432
    (x G P H0 Bf Bd Bt g0 f0 d0 t0:ℝ)(hx:1≤x)
    (hG:0≤G)(hP:0≤P)(hH:0≤H0)
    (hg0:0≤g0)(hf0:0≤f0)(hd0:0≤d0)(ht0:0≤t0)
    (hGcap:G≤g0*x)(hf:Bf≤f0*x^8)(hd:Bd≤d0*x^8)(ht:Bt≤t0*x^8)
    (hfpos:0≤Bf)(hdpos:0≤Bd)(htpos:0≤Bt):
    G*Bf+P*Bd+H0*Bt≤(g0*f0+P*d0+H0*t0)*x^9:=by
  have hx0:0≤x:=by linarith
  have hx8:0≤x^8:=by positivity
  have h8:x^8≤x^9:=by
    rw [show (9:ℕ)=8+1 by decide,pow_add,pow_one]
    exact le_mul_of_one_le_right hx8 hx
  calc
    _≤(g0*x)*(f0*x^8)+P*(d0*x^8)+H0*(t0*x^8):=by
      exact add_le_add (add_le_add (mul_le_mul hGcap hf hfpos (by positivity))
        (mul_le_mul_of_nonneg_left hd hP)) (mul_le_mul_of_nonneg_left ht hH)
    _≤(g0*x)*(f0*x^8)+P*(d0*x^9)+H0*(t0*x^9):=by
      gcongr
    _=_:=by ring

/-- Compulsory actual real β may be the center or an admitted
complex trial on the same physical chart; retain β.re*g²≥1/2.
This pays ancillary solely from the seed count, not the magnitude. -/
theorem actualOldOwnerAncillaryBetaAbsorb432
    (g t S βre c A:ℝ)(hg:0<g)(hc:0<c)(ht:t=g*S)
    (hβ:(1/2:ℝ)≤βre*g^2)(hA:A≤c*S^2/4):
    A≤βre*c*t^2/2:=by
  have h:=mul_le_mul_of_nonneg_right hβ (show 0≤c*S^2/2 by positivity)
  rw [ht]
  nlinarith only [hA,h]

end XuGap
#print axioms XuGap.actualOldOwnerActualScaleAbsorb432
#print axioms XuGap.actualOldOwnerAncillaryBetaAbsorb432
