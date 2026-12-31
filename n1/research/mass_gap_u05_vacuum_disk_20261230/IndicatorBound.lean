import SeaDisk.Indicator

/-! A coefficientwise two-step inequality for a single mode. No inverse or spectral gap appears. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
open scoped ComplexOrder
variable {x m : ℝ}

theorem Indicator.split (h : Indicator x P Q) (j : ℕ) :
    (1-x)*(P.coeff j).re =
      x*(Q.coeff (j+2)).re + (1-x)*(Q.coeff j).re := by
  have e := congrArg (fun R : ℂ[X] => (R.coeff (j+2)).re) h.2.symm
  dsimp only at e
  rw [massQuad,add_mul,mul_assoc (X^2),coeff_C_mul,coeff_X_pow_mul,coeff_add,
    coeff_C_mul,coeff_X_pow_mul,coeff_C_mul,Complex.add_re,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul] at e
  exact e

theorem Indicator.step (h : Indicator x P Q) (u : x ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    (1-x)*(P.coeff j).re ≤ (Q.coeff (j+2)).re + (Q.coeff j).re := by
  rw [h.split]
  exact add_le_add
    (mul_le_of_le_one_left (Complex.nonneg_iff.mp (h.1 _)).1 u.2)
    (mul_le_of_le_one_left (Complex.nonneg_iff.mp (h.1 _)).1 (sub_le_self _ u.1))

#print axioms SeaDisk.Indicator.split
#print axioms SeaDisk.Indicator.step

end SeaDisk
end
