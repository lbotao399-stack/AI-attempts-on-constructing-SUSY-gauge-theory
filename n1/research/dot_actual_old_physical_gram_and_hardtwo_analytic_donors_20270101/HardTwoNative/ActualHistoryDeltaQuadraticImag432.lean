import ActualHistoryAliasQNorm432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Exact real part of the actual analytic q q* slot. Its
imaginary variation is quadratic (not linear), crucial for
uniform nonprincipal denominator separation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualHistCoshQuadraticCap432 (y:ℝ)(hy:|y|≤1):
    Real.cosh y-1≤y^2:=by
  have hsq:y^2≤1:=by
    have h:=pow_le_pow_left₀ (abs_nonneg y) hy 2
    simpa [sq_abs] using h
  have h:=Real.abs_exp_sub_one_le (x:=y^2/2)
    (by rw [abs_of_nonneg (by positivity)]; linarith)
  have he:Real.exp (y^2/2)-1≤y^2:=by
    rw [abs_of_nonneg (by positivity : 0≤y^2/2)] at h
    linarith [le_abs_self (Real.exp (y^2/2)-1)]
  linarith [Real.cosh_le_exp_half_sq y]

theorem actualHistDeltaSlotReal432 (p:HistMomentum)(i:Fin 4):
    (histQ p i*histQstar p i).re=
      4*Real.sin ((p i).re/2)^2-2*Real.cos (p i).re*(Real.cosh (p i).im-1):=by
  have hphase:Complex.exp (Complex.I*p i)*Complex.exp (Complex.I*(-p i))=1:=by
    rw [←Complex.exp_add]
    simp
  have he:histQ p i*histQstar p i=
      2-Complex.exp (Complex.I*p i)-Complex.exp (Complex.I*(-p i)):=by
    simp only [histQ,histQstar,Pi.neg_apply]
    calc
      _=Complex.exp (Complex.I*p i)*Complex.exp (Complex.I*(-p i))-
        Complex.exp (Complex.I*p i)-Complex.exp (Complex.I*(-p i))+1:=by ring
      _=_:=by rw [hphase]; ring
  rw [he]
  simp only [Complex.sub_re,Complex.exp_re,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
    zero_sub,zero_add,Complex.neg_re,Complex.neg_im,neg_neg,Real.cos_neg]
  have hc:Real.cos (p i).re=1-2*Real.sin ((p i).re/2)^2:=by
    calc
      _=Real.cos (2*((p i).re/2)):=congrArg Real.cos (by ring)
      _=_:=Real.cos_two_mul_eq_one_sub _
  rw [Real.cosh_eq]
  norm_num
  linear_combination -2*hc

theorem actualHistDeltaSlotRealLower432 (p:HistMomentum)(i:Fin 4)
    (hy:|(p i).im|≤1):
    4*Real.sin ((p i).re/2)^2-2*(p i).im^2≤
      (histQ p i*histQstar p i).re:=by
  rw [actualHistDeltaSlotReal432]
  have hc:0≤Real.cosh (p i).im-1:=by linarith [Real.one_le_cosh ((p i).im)]
  have hprod:Real.cos (p i).re*(Real.cosh (p i).im-1)≤(p i).im^2:=by
    calc
      _≤1*(Real.cosh (p i).im-1):=mul_le_mul_of_nonneg_right (Real.cos_le_one _) hc
      _≤_:=by simpa using actualHistCoshQuadraticCap432 (p i).im hy
  linarith

theorem actualHistDeltaRealLower432 (p:HistMomentum)(hy:∀i,|(p i).im|≤1):
    (∑i:Fin 4,(4*Real.sin ((p i).re/2)^2-2*(p i).im^2))≤(histDelta p).re:=by
  rw [histDelta,Complex.re_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact actualHistDeltaSlotRealLower432 p i (hy i)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistDeltaRealLower432
