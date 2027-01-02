import ActualOldOwnerProfileFactors432
import ActualCorrectedFreshUnscaledGradesJan02
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Nlinarith
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Exact original optional Haar ratio, genuinely small protected
nonzero profile. Uses Mathlib Trigonometric.Bounds sin_ge_sub_cube
in the original source's imported package. This is stronger than
the compact one bound. Native isolated attempt was stopped to
leave reserved strict replay resources undisturbed; no compile
receipt is claimed. -/
namespace XuGap
noncomputable section

theorem actualOwnerHaarSincRatioLowerJan02(r:ℝ)(hr0:0≤r)(hr1:r≤1):
    1-r^2/3≤actualOldOwnerHaarSincRatio432 r ∧
    0<actualOldOwnerHaarSincRatio432 r:=by
  by_cases hz:r=0
  · simp [actualOldOwnerHaarSincRatio432,hz]
  have hrp:0<r:=lt_of_le_of_ne hr0 (Ne.symm hz)
  have hr2:r^2≤1:=by
    have h:=mul_le_mul_of_nonneg_left hr1 hr0
    nlinarith
  have hd:1-r^2/6≤Real.sin r/r:=by
    apply (le_div_iff₀ hrp).mpr
    calc
      _=r-r^3/6:=by ring
      _≤_:=Real.sin_ge_sub_cube hr0
  have hm:0≤1-r^2/6:=by linarith
  have hsq:=pow_le_pow_left₀ hm hd 2
  have hlo:1-r^2/3≤(Real.sin r/r)^2:=by
    nlinarith [sq_nonneg (r^2)]
  rw [actualOldOwnerHaarSincRatio432,if_neg hz]
  exact ⟨hlo,(show 0<1-r^2/3 by linarith).trans_le hlo⟩

/-- The original analytic radius is at most 2R when the actual
outer profile is nonzero. At zero profile the exact Mayer is
zero even away from the small chart. No log or sinc division
at an inadmissible endpoint is used to show the sharp bound. -/
theorem actualSharpHaarMayerBoundJan02(r p R:ℝ)
    (hR:0≤R)(hs:2*R≤1)(hp:0≤p∧p≤1)(hr0:0≤r)
    (hr:p≠0→r≤2*R):
    ‖Complex.exp ((p:ℂ)*(Real.log (actualOldOwnerHaarSincRatio432 r):ℂ))-1‖≤
      min 1 (4*R^2/3):=by
  by_cases hz:p=0
  · rw [hz]
    simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,sub_self,norm_zero]
    exact le_min (by norm_num) (by positivity)
  have hb:=hr hz
  have hlow:=actualOwnerHaarSincRatioLowerJan02 r hr0 (hb.trans hs)
  have hup:actualOldOwnerHaarSincRatio432 r≤1:=(actualOldOwnerHaarSincRatioBound432 r).2
  have hl:Real.log (actualOldOwnerHaarSincRatio432 r)≤0:=Real.log_nonpos hlow.2.le hup
  have heLo:actualOldOwnerHaarSincRatio432 r≤Real.exp (p*Real.log (actualOldOwnerHaarSincRatio432 r)):=by
    calc
      _=Real.exp (Real.log (actualOldOwnerHaarSincRatio432 r)):=(Real.exp_log hlow.2).symm
      _≤_:=Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonpos_right hp.2 hl)
  have heHi:Real.exp (p*Real.log (actualOldOwnerHaarSincRatio432 r))≤1:=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hp.1 hl)
  rw [←Complex.ofReal_mul,Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr heHi)]
  apply le_min
  · linarith [Real.exp_nonneg (p*Real.log (actualOldOwnerHaarSincRatio432 r))]
  · have hsq:=pow_le_pow_left₀ hr0 hb 2
    nlinarith [hlow.1]

end
end XuGap

namespace Step17Source.Occupied.Marked
open XuGap
noncomputable section
/-- Exact evenness of the actual completed sinc squared ratio,
including its original value at zero. -/
theorem actualOwnerHaarSincRatioEvenJan02(r:ℝ):
    actualOldOwnerHaarSincRatio432 (-r)=actualOldOwnerHaarSincRatio432 r:=by
  by_cases hz:r=0
  · simp [hz]
  · simp [actualOldOwnerHaarSincRatio432,hz,Real.sin_neg]

/-- Exact constant and linear vanishing of the original radial
Haar log: the ratio is one at zero and its actual evenness
forces the derivative to vanish. The higher smooth Taylor
bounds still use the genuine protected analytic chart. -/
theorem actualHaarRadialFlatZerosJan02(rad:ℝ):
    actualOldShortTaylor432 (actualCorrectedHaarRadialEnergyJan02 rad) 0=0 ∧
    actualOldShortTaylor432 (actualCorrectedHaarRadialEnergyJan02 rad) 1=0:=by
  let f:=actualCorrectedHaarRadialEnergyJan02 rad
  refine ⟨?_,?_⟩
  · simp [actualOldShortTaylor432,actualCorrectedHaarRadialEnergyJan02,
      actualOldOwnerHaarSincRatio432]
  · have heven:(fun s:ℝ=>f (-s))=f:=by
      funext s
      simp [f,actualCorrectedHaarRadialEnergyJan02,neg_mul,
        actualOwnerHaarSincRatioEvenJan02]
    have h:=deriv_comp_neg f 0
    rw [heven,neg_zero] at h
    have h2:(2:ℂ)*deriv f 0=0:=by
      calc
        _=deriv f 0+deriv f 0:=by ring
        _= -deriv f 0+deriv f 0:=congrArg (fun q:ℂ=>q+deriv f 0) h
        _=0:=neg_add_cancel _
    have hz:deriv f 0=0:=(mul_eq_zero.mp h2).resolve_left (by norm_num)
    simpa [actualOldShortTaylor432,f] using hz

/-- Exact original graded Haar endpoint, not a second profile
or a second Mayer. The actual even analytic radial germ has the
stated constant/linear zeros. The actual affine profile radius
receipt supplies hr on the protected nonzero branch. -/
theorem actualSharpHaarRadialMayerOnePriceJan02(rad outer R:ℝ)
    (hR:0≤R)(hs:2*R≤1)(hp:0≤outer∧outer≤1)(hrad:0≤rad)
    (hr:outer≠0→rad≤2*R):
    ‖actualCorrectedRadialUnscaledMayerJan02
      (actualCorrectedHaarRadialEnergyJan02 rad) outer 1‖≤min 1 (4*R^2/3):=by
  obtain ⟨h0,h1⟩:=actualHaarRadialFlatZerosJan02 rad
  rw [actualCorrectedRadialUnscaledMayerOneJan02 _ outer h0 h1]
  split
  · simp only [norm_zero]
    exact le_min (by norm_num) (by positivity)
  · simpa [actualCorrectedHaarRadialEnergyJan02,neg_mul,mul_neg] using
      actualSharpHaarMayerBoundJan02 rad outer R hR hs hp hrad hr

end
end Step17Source.Occupied.Marked
