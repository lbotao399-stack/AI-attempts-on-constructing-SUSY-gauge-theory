import BochnerLayer
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! A bounded Borel polar selector with the entire rank-deficient
stratum assigned zero. This is not the partial isometry at rank two. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open MeasureTheory Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
namespace Gauge1655

abbrev Array36 := Matrix (Fin 3) (Fin 6) ℂ
abbrev Sq3 := Matrix (Fin 3) (Fin 3) ℂ
local instance : CStarAlgebra Sq3 := {}

def gram (Y : Array36) : Sq3 := Y * Yᴴ
def root (Y : Array36) : Sq3 := CFC.sqrt (gram Y)
def polar (Y : Array36) : Array36 := (root Y)⁻¹ * Y

theorem gramPos (Y : Array36) : 0 ≤ gram Y :=
  (Matrix.posSemidef_self_mul_conjTranspose Y).nonneg

theorem rootPos (Y : Array36) : 0 ≤ root Y := CFC.sqrt_nonneg _

theorem rootSquare (Y : Array36) : root Y * root Y = gram Y :=
  CFC.sqrt_mul_sqrt_self _ (gramPos Y)

theorem rootAdjoint (Y : Array36) : (root Y)ᴴ = root Y :=
  (Matrix.nonneg_iff_posSemidef.mp (rootPos Y)).isHermitian

theorem rootUnit (Y : Array36) : IsUnit (root Y).det ↔ IsUnit (gram Y) := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact CFC.isUnit_sqrt_iff _ (gramPos Y)

theorem polarZero (Y : Array36) (h : ¬ IsUnit (gram Y)) : polar Y = 0 := by
  rw [polar,Matrix.nonsing_inv_apply_not_isUnit _ (mt (rootUnit Y).mp h),Matrix.zero_mul]

theorem polarRows (Y : Array36) (h : IsUnit (gram Y)) : polar Y * (polar Y)ᴴ = 1 := by
  have u := (rootUnit Y).mpr h
  rw [polar,Matrix.conjTranspose_mul,Matrix.conjTranspose_nonsing_inv,rootAdjoint,
    ← Matrix.mul_assoc,Matrix.mul_assoc (root Y)⁻¹ Y]
  change (root Y)⁻¹ * gram Y * (root Y)⁻¹ = 1
  rw [← rootSquare,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ u,one_mul,
    Matrix.mul_nonsing_inv _ u]

theorem polarBilinear (Y : Array36) (real : Yᴴ = Yᵀ) : (polar Y)ᴴ = (polar Y)ᵀ := by
  have s : (gram Y)ᵀ = gram Y := by
    rw [gram,real,Matrix.transpose_mul,Matrix.transpose_transpose]
  have t : root Y = (root Y)ᵀ := by
    apply CFC.sqrt_unique _ ((Matrix.nonneg_iff_posSemidef.mp (rootPos Y)).transpose.nonneg)
    rw [← Matrix.transpose_mul,rootSquare,s]
  rw [polar,Matrix.conjTranspose_mul,Matrix.transpose_mul,real,
    Matrix.conjTranspose_nonsing_inv,Matrix.transpose_nonsing_inv,rootAdjoint,← t]

theorem polarTrace (Y : Array36) (h : IsUnit (gram Y)) (real : Yᴴ = Yᵀ) :
    ∑ i, ∑ p, polar Y i p * polar Y i p = 3 := by
  have q := polarRows Y h
  rw [polarBilinear Y real] at q
  have z (i : Fin 3) : ∑ p, polar Y i p * polar Y i p = 1 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] using
      Matrix.ext_iff.mpr q i i
  simp [z]

theorem polarBound (Y : Array36) (i : Fin 3) (p : Fin 6) : ‖polar Y i p‖ ≤ 1 := by
  by_cases h : IsUnit (gram Y)
  · have row : ∑ j, ‖polar Y i j‖^2 = (1 : ℝ) := by
      have q := Matrix.ext_iff.mpr (polarRows Y h) i i
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
        Complex.mul_conj,Complex.normSq_eq_norm_sq,Matrix.one_apply_eq] at q
      exact_mod_cast q
    have le : ‖polar Y i p‖^2 ≤ (1 : ℝ) :=
      (single_le_sum (f := fun j => ‖polar Y i j‖^2)
        (fun j _ => sq_nonneg _) (mem_univ p)).trans_eq row
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp le
  · simp [polarZero Y h]

variable {Ω : Type} [TopologicalSpace Ω] {Y : Ω → Array36}

theorem rootContinuous (c : Continuous Y) : Continuous (fun x => root (Y x)) :=
  CFC.continuousOn_sqrt.comp_continuous (c.matrix_mul c.matrix_conjTranspose)
    (fun x => gramPos (Y x))

theorem polarMeasurable [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (c : Continuous Y)
    (i : Fin 3) (p : Fin 6) : Measurable (fun x => polar (Y x) i p) := by
  have r := rootContinuous c
  simp only [polar,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.mul_apply,Matrix.smul_apply,
    smul_eq_mul]
  exact Finset.measurable_fun_sum _ fun j _ =>
    (r.matrix_det.measurable.inv.mul
      (r.matrix_adjugate.matrix_elem i j).measurable).mul (c.matrix_elem j p).measurable

theorem polarGood [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (c : Continuous Y) (i : Fin 3) (p : Fin 6) :
    (bochner μ).good (fun x => polar (Y x) i p) :=
  good_of_bound μ (polarMeasurable c i p) (fun x => polarBound (Y x) i p)

end Gauge1655
