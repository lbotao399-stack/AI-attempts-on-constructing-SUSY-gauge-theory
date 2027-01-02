import MinorPrefix
import MinorFinite
import SigmaGrowth
import MinorRatio

/-! # Absolute mixed moments from finitely many mass coefficients

The truncation order depends only on the number of fields. All integrals
use the original gauge law. Division is performed after gauge integration.
-/
namespace Paper.Occupied
open MeasureTheory YM.CF YM.CF.Fock ConnectedCutoff
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} {k : ℕ} (cut : Lattice N)

theorem column_mass_prefix (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor 1 a) *
        massPrefix (massPoly cut (fermionLinks U)) (4*k) := by
  let f : Grassmann N →ₗ[ℂ] ℂ :=
    (reading (filled (physicalQ N) (physicalJ N))
      (filled (physicalP cut (fermionLinks U)) (physicalJ N))) ∘ₗ
      (rawSource (physicalJ N) (physicalJ_skew N)).toLinearMap
  exact minor_column_finite f (fun w hw =>
    (amplitude_mass_prefix cut _ h w).trans
      (massPrefix_mono (massPoly_nonneg cut _ h) (by omega))) U x l Z

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem moment_mass_prefix (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) :
    (∫ U, ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ∂μ) ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor 1 a) *
        ∑ j ∈ Finset.range (4*k+1), massCoeff cut μ j := by
  unfold massCoeff
  rw [← integral_finsetSum _ (fun j _ => massCoeff_integrable cut h j),← integral_const_mul]
  apply integral_mono_ae (amplitude_integrable cut h (column_tame x l Z)).norm
    ((integrable_finsetSum _ (fun j _ => massCoeff_integrable cut h j)).const_mul _)
  filter_upwards [h] with U hu
  exact column_mass_prefix cut U hu x l Z

theorem baseMoment_mass_prefix (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) (h0 : 0 < massPartition cut μ 0)
    (hk : 4*k ≤ 6*N.val^4) :
    ‖baseMoment cut μ (column x l Z) / baseMoment cut μ (fun _ => 1)‖ ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor 1 a) *
        ∑ j ∈ Finset.range (4*k+1), ‖sigmaMoment cut μ j‖ / (j.factorial:ℝ) := by
  rw [norm_div,base_vacuum cut h,Complex.norm_real,Real.norm_of_nonneg h0.le]
  apply le_trans (div_le_div_of_nonneg_right
    ((norm_integral_le_integral_norm _).trans (moment_mass_prefix cut h x l Z)) h0.le)
  rw [mul_div_assoc,Finset.sum_div]
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hp : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hn := massCoeff_nonneg cut h j
  have he := Finset.mem_range.mp hj
  rw [sigmaMoment_eq cut h j (by omega),Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  field_simp

end
end Paper.Occupied
