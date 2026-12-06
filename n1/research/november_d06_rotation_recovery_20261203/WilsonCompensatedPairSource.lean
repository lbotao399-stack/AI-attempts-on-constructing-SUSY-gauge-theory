import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace WilsonCompensatedPairSource
theorem literal_pair_coefficients : (480 : ℚ)/192=5/2 ∧ (16 : ℚ)/192=1/12 := by norm_num
theorem optimal_diagonal (l : ℝ) : (5/2 : ℝ)-6*l=0 ↔ l=5/12 := by
  constructor <;> intro h <;> linarith
theorem nonzero_cross (l : ℝ) : (1/12 : ℝ)-l*0=1/12 := by ring
theorem gaussian_orthogonality (d o : ℝ) (hs : d^2+o^2≠0) :
    6*d*o-(2*d*o/(d^2+o^2))*(3*(d^2+o^2))=0 := by
  field_simp [hs]
  ring
theorem gaussian_residual (d o : ℝ) (hs : d^2+o^2≠0) :
    3*(d^2+o^2)-(2*d*o/(d^2+o^2))*(6*d*o)=
      3*(d^2-o^2)^2/(d^2+o^2) := by
  field_simp [hs]
  ring
theorem gaussian_inverse_simplify (a b : ℝ) (hs : a^2+b^2≠0)
    (hd : a^2-b^2≠0) :
    3*((a/(a^2-b^2))^2-((-b)/(a^2-b^2))^2)^2 /
      ((a/(a^2-b^2))^2+((-b)/(a^2-b^2))^2) = 3/(a^2+b^2) := by
  field_simp [hs,hd]
theorem arbitrary_scalar_mix (l qz cz : ℝ) (hq : qz=0) :
    (5/2-6*l)*qz+(1/12)*cz=cz/12 := by rw [hq]; ring
theorem gaussian_uniform_margin : (3 : ℚ)/((31/5)^2+(1/150)^2)>1/13 := by norm_num
#print axioms literal_pair_coefficients
#print axioms optimal_diagonal
#print axioms nonzero_cross
#print axioms gaussian_orthogonality
#print axioms gaussian_residual
#print axioms gaussian_inverse_simplify
#print axioms arbitrary_scalar_mix
#print axioms gaussian_uniform_margin
end WilsonCompensatedPairSource
