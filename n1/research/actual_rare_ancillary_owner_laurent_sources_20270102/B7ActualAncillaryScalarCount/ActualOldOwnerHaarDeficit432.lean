import OriginalActualGeneratedOwnerData851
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
