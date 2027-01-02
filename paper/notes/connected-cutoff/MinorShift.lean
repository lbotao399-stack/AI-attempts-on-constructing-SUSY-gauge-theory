import MarkedPolynomial
import MinorPerturb
import MinorLaw

/-! # A perturbation of the full Gaussian on the regular set -/
namespace Paper.Occupied
open YM.CF YM.CF.Fock ConnectedCutoff
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} {m : ℝ} {k : ℕ}

def perturbed (cut : Lattice N) (U : GaugeField (N*2)) (E : FieldOp N)
    (O : Grassmann N) : ℂ :=
  berezin (gaussian (pairForm cut U + E) * O) / massIntegral N

theorem perturbed_kernel (cut : Lattice N) (U : GaugeField (N*2))
    (B : FieldOp N) (O : Grassmann N) :
    perturbed cut U (onSpin chargeConj * (B - overlap cut (fermionLinks U))) O =
      berezin (gaussian (onSpin chargeConj * B) * O) / massIntegral N := by
  rw [perturbed,pairForm,← mul_add,add_sub_cancel]

theorem perturbed_diff (cut : Lattice N) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) (E : FieldOp N) (O : Grassmann N) :
    perturbed cut U E O - amplitude cut (fermionLinks U) O =
      amplitude cut (fermionLinks U) ((gaussianOn E - 1) * O) := by
  apply mul_right_cancel₀ (mass_ne (N:=N))
  rw [sub_mul,perturbed,div_mul_cancel₀ _ mass_ne,physical_reading cut _ h,
    physical_reading cut _ h,← map_sub]
  change berezin (gaussianOn (pairForm cut U + E) * O - gaussianOn (pairForm cut U) * O) =
    berezin (gaussianOn (pairForm cut U) * ((gaussianOn E - 1) * O))
  rw [gaussian_add,mul_assoc,sub_mul,one_mul,mul_sub]

private theorem mixed_perturbation (f : Grassmann N →ₗ[ℂ] ℂ)
    {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hf : ∀ w : List (Component N), ‖f (word w)‖ ≤ r^w.length * C)
    (U : GaugeField (N*2)) (E : FieldOp N) (x : Fin k → Lattice N)
    (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    ‖f ((gaussianOn E - 1) * column x l Z U)‖ ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor r a) *
        ((Real.exp (insertionCost r E) - 1) * C) :=
  minor_column_weighted (f ∘ₗ LinearMap.mulLeft ℂ (gaussianOn E - 1))
    (gaussian_perturb_word_bound f hf hr hC E) U x l Z

theorem perturbed_column (cut : Lattice N) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) (hm : 0 < m) (hm1 : m ≤ 1)
    (E : FieldOp N) (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    ‖perturbed cut U E (column x l Z U) - amplitude cut (fermionLinks U) (column x l Z U)‖ ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) *
        ((Real.exp (insertionCost (Real.sqrt m)⁻¹ E) - 1) *
          ‖gluinoIntegral cut (fermionLinks U) m 0‖) := by
  let f : Grassmann N →ₗ[ℂ] ℂ :=
    (reading (filled (physicalQ N) (physicalJ N))
      (filled (physicalP cut (fermionLinks U)) (physicalJ N))) ∘ₗ
      (rawSource (physicalJ N) (physicalJ_skew N)).toLinearMap
  rw [perturbed_diff cut U h]
  exact mixed_perturbation f (inv_nonneg.mpr (Real.sqrt_nonneg m))
    (norm_nonneg (gluinoIntegral cut (fermionLinks U) m 0))
    (mass_word_bound cut _ h hm hm1) U E x l Z

end
end Paper.Occupied
