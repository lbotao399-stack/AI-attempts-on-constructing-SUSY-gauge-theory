import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact original frozen chart scalar s_g=(2πg²)^{3/2}j(0),
dim SU(2)=3. A single physical frozen link, not per color or
signed channel. Explicit logarithmic budget. Source-only. -/
noncomputable section
namespace XuGap
open scoped BigOperators

def actualOldOwnerChartSg432 (j0 g:ℝ):ℂ:=
  ((Real.sqrt (2*Real.pi))^3*j0*g^3:ℝ)

def actualOldOwnerChartG432 (j0 g:ℝ):ℝ:=
  max 0 (-Real.log ((Real.sqrt (2*Real.pi))^3*j0))+3*Real.log (1/g)

theorem actualOldOwnerChartSgBound432 (j0 g:ℝ)(hj:0<j0)(hg:0<g)(hg1:g≤1):
    let G:=actualOldOwnerChartG432 j0 g
    0≤G ∧ ‖(actualOldOwnerChartSg432 j0 g)⁻¹‖≤Real.exp G:=by
  let c:ℝ:=(Real.sqrt (2*Real.pi))^3*j0
  have hc:0<c:=by dsimp [c]; positivity
  have hginv:0<1/g:=by positivity
  have hlog:0≤Real.log (1/g):=Real.log_nonneg (by
    apply (le_div_iff₀ hg).mpr; simpa using hg1)
  have hG:0≤actualOldOwnerChartG432 j0 g:=add_nonneg (le_max_left _ _) (by positivity)
  refine ⟨hG,?_⟩
  have he:Real.exp (-Real.log c+3*Real.log (1/g))=(c*g^3)⁻¹:=by
    rw [Real.exp_add,Real.exp_neg,Real.exp_log hc,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,
      Real.exp_nat_mul,Real.exp_log hginv]
    field_simp [hc.ne',hg.ne']
  rw [actualOldOwnerChartSg432,←Complex.ofReal_inv,Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  change (c*g^3)⁻¹≤Real.exp _
  rw [←he]
  apply Real.exp_le_exp.mpr
  change -Real.log c + 3*Real.log (1/g) ≤ max 0 (-Real.log c) + 3*Real.log (1/g)
  linarith [le_max_right 0 (-Real.log c)]

/-- Actual real formula agrees with the physical Gaussian scale
(2πg²)^(3/2), not with one scalar per fine color. -/
theorem actualOldOwnerChartSgGaussian432 (j0 g:ℝ)(hj:0<j0)(hg:0<g):
    actualOldOwnerChartSg432 j0 g=
      (((2*Real.pi*g^2)^(3/2:ℝ))*j0:ℝ):=by
  unfold actualOldOwnerChartSg432
  congr 1
  rw [show (3/2:ℝ)=(1/2:ℝ)*3 by norm_num,
    Real.rpow_mul (by positivity),←Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_sq hg.le]
  rw [Real.rpow_ofNat, mul_pow]
  ring

end XuGap
#print axioms XuGap.actualOldOwnerChartSgBound432
#print axioms XuGap.actualOldOwnerChartSgGaussian432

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
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hπ]
  unfold actualOwnerComplexChartSg432
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hj,Complex.norm_exp]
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
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hpow hj.le)
    _=(j0*(2*Real.pi*g^2)^(3/2:ℝ))⁻¹*(3:ℝ)^(3/2:ℝ):=by
      rw [Real.div_rpow (by positivity) (by norm_num)]
      field_simp [hj.ne',Real.rpow_pos_of_pos hB (3/2:ℝ)]
    _≤Real.exp (actualOldOwnerChartG432 j0 g)*Real.exp ((3/2:ℝ)*Real.log 3):=by
      rw [mul_comm (3/2:ℝ) (Real.log 3),←Real.rpow_def_of_pos (by norm_num:(0:ℝ)<3)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh:=hsg.2
      rw [hreal,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at hh
      simpa [mul_comm] using hh
    _=_:=by rw [Real.exp_add]

end XuGap
#print axioms XuGap.actualOwnerComplexChartSgNorm432
#print axioms XuGap.actualOwnerComplexChartSgBound432

namespace Step17Source.Occupied.Marked
noncomputable section
def actualOldNativePauliRadius432(v:Fin 3→ℝ):ℝ:=Real.sqrt (∑c,v c^2)
def actualOldNativePauliDensity432(v:Fin 3→ℝ):ℝ:=
    (Real.sinc (actualOldNativePauliRadius432 v))^2/(2*Real.pi^2)
theorem actualOldNativePauliDensityAtZero432:
    actualOldNativePauliDensity432 0=1/(2*Real.pi^2):=by
  simp [actualOldNativePauliDensity432,actualOldNativePauliRadius432]

def actualOldNativeHaarGaussianConstant432(y:ℝ):ℝ:=
    (2*Real.pi*((Real.sqrt y)⁻¹)^2)^((3:ℝ)/2)*actualOldNativePauliDensity432 0
theorem actualOldNativeHaarGaussianConstantExact432(y:ℝ):
    actualOldNativeHaarGaussianConstant432 y=
      (2*Real.pi*((Real.sqrt y)⁻¹)^2)^((3:ℝ)/2)/(2*Real.pi^2):=by
  unfold actualOldNativeHaarGaussianConstant432
  rw [actualOldNativePauliDensityAtZero432]
  ring
theorem actualOldNativeHaarGaussianConstantPos432(y:ℝ)(hy:0<y):
    0<actualOldNativeHaarGaussianConstant432 y:=by
  rw [actualOldNativeHaarGaussianConstantExact432]
  positivity

def actualOldNativeLiteralComplexHaarGaussianScalar432(β:ℂ):ℂ:=
    XuGap.actualOwnerComplexChartSg432 (actualOldNativePauliDensity432 0) β
theorem actualOldNativeLiteralComplexHaarGaussianScalarNorm432(β:ℂ)(hβ:β≠0):
    ‖actualOldNativeLiteralComplexHaarGaussianScalar432 β‖=
      (1/(2*Real.pi^2))*(2*Real.pi/‖β‖)^(3/2:ℝ):=by
  rw [actualOldNativeLiteralComplexHaarGaussianScalar432,actualOldNativePauliDensityAtZero432]
  exact XuGap.actualOwnerComplexChartSgNorm432 _ (by positivity) β hβ
theorem actualOldNativeLiteralComplexHaarGaussianScalarBound432(g:ℝ)(hg:0<g)(hg1:g≤1)(β:ℂ)(hβ:β≠0)(hcap:‖β‖≤3/g^2):
    ‖(actualOldNativeLiteralComplexHaarGaussianScalar432 β)⁻¹‖≤
      Real.exp (XuGap.actualOldOwnerChartG432 (1/(2*Real.pi^2)) g+(3/2:ℝ)*Real.log 3):=by
  rw [actualOldNativeLiteralComplexHaarGaussianScalar432,actualOldNativePauliDensityAtZero432]
  exact XuGap.actualOwnerComplexChartSgBound432 _ g (by positivity) hg hg1 β hβ hcap
#print axioms actualOldNativeLiteralComplexHaarGaussianScalarBound432
#print axioms actualOldNativePauliDensityAtZero432
#print axioms actualOldNativeHaarGaussianConstantExact432
#print axioms actualOldNativeHaarGaussianConstantPos432
#print axioms actualOldNativeLiteralComplexHaarGaussianScalarNorm432
end
end Step17Source.Occupied.Marked
