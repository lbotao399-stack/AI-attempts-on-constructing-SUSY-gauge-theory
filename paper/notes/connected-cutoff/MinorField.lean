import MinorMass
import MinorColumn

/-! # The massive comparison for arbitrary physical columns -/
namespace Paper.Occupied
open YM.CF YM.CF.Fock ConnectedCutoff
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} {m : ℝ} {k : ℕ}

theorem mass_column (cut : Lattice N) (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    (hm : 0 < m) (hm1 : m ≤ 1) (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) :
    ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) *
        ‖gluinoIntegral cut (fermionLinks U) m 0‖ := by
  let f : Grassmann N →ₗ[ℂ] ℂ :=
    (reading (filled (physicalQ N) (physicalJ N))
      (filled (physicalP cut (fermionLinks U)) (physicalJ N))) ∘ₗ
      (rawSource (physicalJ N) (physicalJ_skew N)).toLinearMap
  exact minor_column_weighted f (mass_word_bound cut _ h hm hm1) U x l Z

theorem mass_berezin (cut : Lattice N) (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    (hm : 0 < m) (hm1 : m ≤ 1) (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) :
    ‖berezin (gaussian (onSpin chargeConj * overlap cut (fermionLinks U)) * column x l Z U)‖ ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) *
        ‖gluinoIntegral cut (fermionLinks U) m 0‖ := by
  rw [← physical_reading cut _ h,norm_mul,mass_integral_norm,mul_one]
  exact mass_column cut U h hm hm1 x l Z

end
end Paper.Occupied
