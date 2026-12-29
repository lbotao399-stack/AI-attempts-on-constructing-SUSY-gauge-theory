import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
open scoped ComplexConjugate
namespace XuGap
variable {H K:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Actual unit energy bands have H_j=j+T_j, H_k=k+T_k
with both remainders contractions. A separated output band therefore
requires no inversion of an unbounded operator. -/
theorem actualSeparatedPointBandGap (T:H→L[ℂ]H) (V:K→L[ℂ]K)
    (hT:‖T‖≤1) (hV:‖V‖≤1) (d:ℝ) (hd:0≤d) (A:K→L[ℂ]H):
    (d-2)*‖A‖≤‖(d:ℂ)•A + T.comp A - A.comp V‖:=by
  let B:K→L[ℂ]H := (d:ℂ)•A + T.comp A - A.comp V
  have he:(d:ℂ)•A=B-T.comp A+A.comp V:=by dsimp [B]; abel
  have h1:‖T.comp A‖≤‖A‖:=
    (ContinuousLinearMap.opNorm_comp_le T A).trans (by nlinarith [norm_nonneg A])
  have h2:‖A.comp V‖≤‖A‖:=
    (ContinuousLinearMap.opNorm_comp_le A V).trans (by nlinarith [norm_nonneg A])
  have h3: d*‖A‖=‖(d:ℂ)•A‖:=by
    calc
      d*‖A‖=‖(d:ℂ)‖*‖A‖:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
      _=‖(d:ℂ)•A‖:=(norm_smul (d:ℂ) A).symm
  have h4:d*‖A‖≤‖B‖+‖A‖+‖A‖:=by
    rw [h3,he]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add_left h1 _)) h2)
  linarith

#print axioms XuGap.actualSeparatedPointBandGap
end XuGap
