import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace XuGap
/-- Exact elementary invariant in original Short (14). Supply the
actual recurrence, its original F bound and original input norms;
then the multi-cell output retains the single neutral r gain. -/
theorem actualShortFilledRecurrence (r g h A p F E out:ℝ)
    (hr:0≤r) (hA:0≤A) (hp:0≤p) (hF:0≤F)
    (hhr:h≤r) (hSq:(g+h)^2≤r)
    (hFcap:F*(4*(1+A)*(1+p))≤Real.exp (-E))
    (hout:out≤F*(A*h+p*(g+h)^2)):
    out≤r*Real.exp (-E)/4:=by
  have hnum:A*h+p*(g+h)^2≤(1+A)*(1+p)*r:=by
    have ha:=mul_le_mul_of_nonneg_left hhr hA
    have hb:=mul_le_mul_of_nonneg_left hSq hp
    have hc:0≤A*p*r:=mul_nonneg (mul_nonneg hA hp) hr
    nlinarith
  calc
    out≤F*((1+A)*(1+p)*r):=hout.trans (mul_le_mul_of_nonneg_left hnum hF)
    _=r*(F*(4*(1+A)*(1+p)))/4:=by ring
    _≤r*Real.exp (-E)/4:=by linarith [mul_le_mul_of_nonneg_left hFcap hr]
#print axioms actualShortFilledRecurrence
end XuGap
