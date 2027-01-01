import ChargeLimit.NearRay.Count
import ChargeLimit.Bulk.Mass

/-! Translate the normalized holomorphic determinant bound back to the article's oriented massless Pfaffian at every seam. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open Matrix
open ComplexLink (Patch block)
open FlatCost (Budget scaled)
open Bulk (count)
open Chart.Coordinates (vector vector_bound)
open scoped NNReal
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ} {P : Patch} {r d : ℝ}
open FlatDet (reference vacuum)
variable {D n j : ℕ} {t : ℝ} {V : GaugeField N}

open scoped ComplexOrder

lemma real_norm (cut : Lattice N) (hv : Paper.Regular V) :
    vacuum cut V 0 = (gluinoIntegral cut V 0 0).re := by
  have hp := (Complex.le_def.mp (gluino_nonneg cut _ hv)).1
  rw [vacuum,← Relative.real_pf cut hv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,Complex.ofReal_re]

lemma exact_sq (cut : Lattice N) (h : Paper.Regular (Tree.lift A t)) :
    ‖ray cut A t‖ = vacuum cut (Tree.lift A t) 0 ^ 2 / reference cut 0 ^ 2 := by
  rw [ray,ComplexLink.wilson_real,Relative.relative_pf cut h,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),div_pow,
    real_norm cut h,reference,real_norm cut trivial_regular]

lemma transfer (hd : 0 < D) (h : Paper.Regular (Tree.lift A t))
    (hf : 1 ≤ factor D n * ‖ray cut A t‖) :
    reference cut 0 ≤ factor D n * vacuum cut (Tree.lift A t) 0 := by
  rw [exact_sq cut h,← mul_div_assoc,le_div_iff₀
    (sq_pos_of_pos (FlatDet.reference_pos cut le_rfl zero_le_one)),one_mul] at hf
  refine le_of_sq_le_sq (hf.trans ?_)
    (mul_nonneg (factor_pos hd n).le (FlatDet.vacuum_nn ..))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (le_self_pow₀ (unit hd n) (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _)

end ChargeLimit.NearRay
