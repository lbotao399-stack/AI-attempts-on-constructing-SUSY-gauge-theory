import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D06BianchiRawCurl

theorem oriented_cube_product {G : Type*} [Group G] (a b c d e : G) :
    b⁻¹ * (b*d*e⁻¹*c⁻¹) * c * (e*a⁻¹) * a * d⁻¹ = 1 := by
  simp [mul_assoc]

theorem curl_support_row
    (x₁ x₂ x₃ x₄ x₅ x₆ : ℚ)
    (hc : x₁+x₂+x₃+x₄+x₅+x₆=0) :
    -x₁-x₆-(x₄+x₅)-x₃=x₂ := by linarith

theorem cube_extension_energy
    (x₁ x₂ x₃ x₄ x₅ x₆ : ℚ) :
    x₅^2+x₁^2+x₃^2+x₆^2+(x₄+x₅)^2 ≤
      3*(x₁^2+x₂^2+x₃^2+x₄^2+x₅^2+x₆^2) := by
  nlinarith [sq_nonneg (x₄-x₅), sq_nonneg x₁, sq_nonneg x₂, sq_nonneg x₃,
    sq_nonneg x₄, sq_nonneg x₆]

theorem ordered_pair_log_coefficient
    (xx yy xy yx : ℚ) :
    (xx/2 + yy/2 + xy) - (xx+yy+xy+yx)/2 = (xy-yx)/2 := by ring

theorem ordered_nonzero_example :
    (((1:ℚ)*1-0*0) + (1*(-1)-0*(-1)) + (0*(-1)-1*(-1)))/2 = 1/2 := by
  norm_num

theorem closed_array_projection_price (z₁ z₂ z₃ z₄ z₅ z₆ s : ℚ)
    (hs : z₁+z₂+z₃+z₄+z₅+z₆ = s) :
    z₁^2+z₂^2+z₃^2+z₄^2+z₅^2+z₆^2 =
      s^2/6 + (z₁-s/6)^2+(z₂-s/6)^2+(z₃-s/6)^2+(z₄-s/6)^2+
        (z₅-s/6)^2+(z₆-s/6)^2 := by
  rw [← hs]
  ring

theorem covariance_witness_arithmetic :
    (4:ℚ) / (16*3) = 1/12 ∧
    2*(1/12)^2*(1/8)^2 = (1:ℚ)/4608 := by norm_num

#print axioms oriented_cube_product
#print axioms curl_support_row
#print axioms cube_extension_energy
#print axioms ordered_pair_log_coefficient
#print axioms ordered_nonzero_example
#print axioms closed_array_projection_price
#print axioms covariance_witness_arithmetic

end D06BianchiRawCurl
