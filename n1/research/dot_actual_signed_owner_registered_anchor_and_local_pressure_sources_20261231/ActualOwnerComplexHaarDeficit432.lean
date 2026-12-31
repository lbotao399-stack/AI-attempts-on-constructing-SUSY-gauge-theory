import ActualOldOwnerHaarDeficit432
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Exact physical dimension-3 Gaussian normalization on the
actual complex beta sector. The principal logarithm matches the
real positive branch; modulus uses real exponent, one scalar per
frozen physical link. Source-only. -/
noncomputable section
namespace XuGap

def actualOwnerComplexChartSg432 (j0:ℝ)(β:ℂ):ℂ:=
  (j0:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log ((2*Real.pi:ℂ)/β))

theorem actualOwnerComplexChartSgNorm432 (j0:ℝ)(hj:0<j0)(β:ℂ)(hβ:β≠0):
    ‖actualOwnerComplexChartSg432 j0 β‖=
      j0*(2*Real.pi/‖β‖)^(3/2:ℝ):=by
  have hπ:0<2*Real.pi:=by positivity
  have hn:0<‖β‖:=norm_pos_iff.mpr hβ
  have hnorm:‖(2*Real.pi:ℂ)/β‖=2*Real.pi/‖β‖:=by
    rw [norm_div,show (2*Real.pi:ℂ)=((2*Real.pi:ℝ):ℂ) by norm_cast,
      Complex.norm_real,abs_of_pos hπ]
  unfold actualOwnerComplexChartSg432
  rw [norm_mul,Complex.norm_real,abs_of_pos hj,Complex.norm_exp]
  have h:((3/2:ℂ)*Complex.log ((2*Real.pi:ℂ)/β)).re=
      (3/2:ℝ)*Real.log (2*Real.pi/‖β‖):=by
    rw [Complex.mul_re,Complex.log_re,hnorm]
    norm_num
  rw [h,Real.rpow_def_of_pos (div_pos hπ hn),mul_comm (3/2:ℝ)]

/-- Actual physical real reference g band: |β|≤3g^-2.
One added logarithmic constant pays the entire complex modulus
relative to the original real reference scalar. -/
theorem actualOwnerComplexChartSgBound432 (j0 g:ℝ)(hj:0<j0)(hg:0<g)(hg1:g≤1)
    (β:ℂ)(hβ:β≠0)(hcap:‖β‖≤3/g^2):
    ‖(actualOwnerComplexChartSg432 j0 β)⁻¹‖≤
      Real.exp (actualOldOwnerChartG432 j0 g+(3/2:ℝ)*Real.log 3):=by
  have hπ:0<2*Real.pi:=by positivity
  have hn:0<‖β‖:=norm_pos_iff.mpr hβ
  have hA:0<2*Real.pi/‖β‖:=div_pos hπ hn
  have hB:0<2*Real.pi*g^2:=by positivity
  have hbase:2*Real.pi*g^2/3≤2*Real.pi/‖β‖:=by
    have hh:‖β‖*g^2≤3:=(le_div_iff₀ (sq_pos_of_pos hg)).mp hcap
    apply (le_div_iff₀ hn).mpr
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤2*Real.pi/3 by positivity)]
  have hpow:(2*Real.pi*g^2/3)^(3/2:ℝ)≤(2*Real.pi/‖β‖)^(3/2:ℝ):=
    Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  have hsg:=actualOldOwnerChartSgBound432 j0 g hj hg hg1
  have hreal:=actualOldOwnerChartSgGaussian432 j0 g hj hg
  have hnorm:‖(actualOwnerComplexChartSg432 j0 β)⁻¹‖=
      (j0*(2*Real.pi/‖β‖)^(3/2:ℝ))⁻¹:=by
    rw [norm_inv,actualOwnerComplexChartSgNorm432 j0 hj β hβ]
  rw [hnorm]
  calc
    _≤(j0*(2*Real.pi*g^2/3)^(3/2:ℝ))⁻¹:=
      inv_le_inv_of_le (by positivity) (mul_le_mul_of_nonneg_left hpow hj.le)
    _=(j0*(2*Real.pi*g^2)^(3/2:ℝ))⁻¹*(3:ℝ)^(3/2:ℝ):=by
      rw [Real.div_rpow (by positivity) (by norm_num)]
      field_simp [hj.ne',Real.rpow_pos_of_pos hB (3/2:ℝ)]
    _≤Real.exp (actualOldOwnerChartG432 j0 g)*Real.exp ((3/2:ℝ)*Real.log 3):=by
      rw [←Real.rpow_def_of_pos (by norm_num:(0:ℝ)<3),mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh:=hsg.2
      rw [hreal,norm_inv,Complex.norm_real,abs_of_pos (by positivity)] at hh
      simpa [mul_comm] using hh
    _=_:=by rw [Real.exp_add]

end XuGap
#print axioms XuGap.actualOwnerComplexChartSgBound432
