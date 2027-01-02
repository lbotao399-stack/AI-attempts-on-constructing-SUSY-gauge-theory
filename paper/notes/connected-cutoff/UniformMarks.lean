import RawBound
import FieldBound
import SeaIntegral

/-! # Absolute bounds for all bare fields and joint position tests

The constants do not count lattice modes. The integrated estimate
retains the full gauge weight and precedes the vacuum division. -/
namespace Paper.Occupied
open YM.CF YM.CF.Fock MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
variable {N : ℕ+} {k : ℕ}

theorem generator_norm (i : Component N) :
    ‖rawSource (physicalJ N) (physicalJ_skew N) (gluino i)‖ = Real.sqrt 2 := by
  rw [gluino,raw_vector,raw_single_norm (physicalJ_skew N) (physicalJ_unitary N)]

theorem field_bound (x : Lattice N) (U : GaugeField (N*2)) (l : Field) :
    ‖rawSource (physicalJ N) (physicalJ_skew N) (latticeField x U l)‖ ≤ 18 :=
  raw_field_bound (fun i => (generator_norm i).le) x U l

open ConnectedCutoff

theorem column_bound (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) (U : GaugeField (N*2)) :
    ‖rawSource (physicalJ N) (physicalJ_skew N) (column x l Z U)‖ ≤
      ∏ i, (18 * ∑ m, ‖Z (l i) m‖) :=
  raw_column_bound (fun i => (generator_norm i).le) U x l Z

theorem tested_bound (s : ℝ) (l : Fin k → Field) (Z : Matrix Field Field ℂ)
    (f : (Fin k → Space) → ℂ) (U : GaugeField (N*2)) :
    ‖rawSource (physicalJ N) (physicalJ_skew N)
      (∑ x : Fin k → Lattice N, ((s:ℂ)^(4*k) * f (fun j => position s (x j))) •
        column x l Z U)‖ ≤
    (∑ x : Fin k → Lattice N, |s|^(4*k) * ‖f (fun j => position s (x j))‖) *
      ∏ i, (18 * ∑ m, ‖Z (l i) m‖) := by
  rw [map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [map_smul,norm_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (column_bound x l Z U) (by positivity)

theorem integral_bound {μ : Measure (GaugeField (N*2))}
    (cut : Lattice N) {w : GaugeField (N*2) → ℝ} (hw : Integrable w μ)
    (hn : ∀ᵐ U ∂μ, 0 ≤ w U) (hr : ∀ᵐ U ∂μ, w U ≠ 0 → Regular (fermionLinks U))
    (O : GaugeField (N*2) → Grassmann N) {C : ℝ}
    (hO : ∀ᵐ U ∂μ, w U ≠ 0 → ‖rawSource (physicalJ N) (physicalJ_skew N) (O U)‖ ≤ C)
    (hi : Integrable (fun U => (w U : ℂ) * amplitude cut (fermionLinks U) (O U)) μ) :
    (∫ U, ‖(w U : ℂ) * amplitude cut (fermionLinks U) (O U)‖ ∂μ) ≤ C * ∫ U, w U ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae hi.norm (hw.const_mul C)
  filter_upwards [hn,hr,hO] with U h r a
  by_cases z : w U = 0
  · simp [z]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h,mul_comm C]
  exact mul_le_mul_of_nonneg_left ((amplitude_le_raw cut _ (r z) _).trans (a z)) h

end
end Paper.Occupied
