import ChargeLimit.ScalarSource

/-! Take either real component of the full additive-mass
polynomial. Nilpotence supplies the coefficient formula at all indices. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

variable {N : ℕ+} {A : FieldOp N} {cut : Lattice N} {V : GaugeField N}

def component (A : FieldOp N) (L : ℂ →ₗ[ℝ] ℝ) : ℝ[X] :=
  ∑ j ∈ terms N, C (L (Minor.value A (moment N j))) * Polynomial.X^j

theorem coordinate (A : FieldOp N) (L : ℂ →ₗ[ℝ] ℝ) (j : ℕ) :
    (component A L).coeff j = L (Minor.value A (moment N j)) := by
  rw [component,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq]
  by_cases h : j ∈ terms N
  · rw [if_pos h]
  rw [if_neg h,outside N j h,Minor.value,mul_zero,map_zero,zero_div,map_zero]

theorem series (A : FieldOp N) (L : ℂ →ₗ[ℝ] ℝ) (x : ℝ) :
    (component A L).eval x =
      L (berezin (gaussian (A + (x:ℂ) • Contact.C N)) / massIntegral N) := by
  rw [source_value,map_sum,component,eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm (Minor.value _ _),← Complex.ofReal_pow,
    ← smul_eq_mul (↑(x^i):ℂ),Complex.coe_smul,map_smul,smul_eq_mul,mul_comm]

end ChargeLimit.ScalarMass
