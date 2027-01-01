import ExactContacts.SpreadCap
import ExactContacts.OriginalReading

/-!
# The exact two-unit cap for the original pair
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable (b : Geometry) (β : ℝ) (A : Config b.n)

theorem sum_weights (h : twistedGauge β A ≠ 0) :
    (∑ x, ∑ y, pairEntry A x y) = 2 * unitMass (Magnetic.overlap A) := by
  rw [← site_total b h]
  simp only [Fintype.sum_prod_type (α₁:=Site b.n) (α₂:=Fin 3),bothEnds,oneEnd,XuGap.MagneticGrid.siteWeight]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sample_cap (f g : C(UnitBox,ℝ)) :
    ‖sampledPair f g β A‖ ≤ 2*‖f‖*‖g‖ * sectorDensity β A := by
  rw [sampledPair,norm_mul,Complex.norm_of_nonneg (gauge_positive _ _),sectorDensity]
  by_cases h : twistedGauge β A = 0
  · simp [h]
  rw [mul_left_comm (2*‖f‖*‖g‖)]
  apply mul_le_mul_of_nonneg_left _ (gauge_positive _ _)
  rw [show 2*‖f‖*‖g‖ * unitMass (Magnetic.overlap A) =
    ‖f‖*‖g‖ * (2 * unitMass (Magnetic.overlap A)) by ring,← sum_weights b β A h,
    barePair,Complex.ofReal_one,one_pow,one_mul]
  simp only [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_))
  rw [double_mass,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _)
    (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

variable {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test}

theorem unscaled_density (t : Profiles X.d f g) (i N : ℕ) (s : 2*X.d ≤ P.tr.side i)
    (U : Config (X.size N)) :
    density X i N f g U = sampledPair (folded X.d f) (folded X.d g) (P.tr.β i N) U := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos X i N).ne')
  rw [← original_reading t s,originalDensity,aligned_pair X s N f (t.sep.1 f (by simp)).2,
    aligned_pair X s N g (t.sep.1 g (by simp)).2,density_eq]

theorem density_cap (t : Profiles X.d f g) (i N : ℕ) (s : 2*X.d ≤ P.tr.side i)
    (U : Config (X.size N)) :
    ‖(density X i N f g U).re‖ ≤ (1+2*‖folded X.d f‖*‖folded X.d g‖)^((X.size N)^4)
      * Real.exp (P.tr.β i N)^(6*(X.size N)^4) := by
  rw [unscaled_density t i N s,Real.norm_eq_abs]
  refine ((Complex.abs_re_le_norm _).trans (sample_cap (X.lattice N) _ _ _ _)).trans
    (mul_le_mul ?_ (sector_cap (X.lattice N) _ U (P.tr.β_nonneg _ _))
      (sector_nonneg _ _ _) (by positivity))
  have u : 0 ≤ 2*‖folded X.d f‖*‖folded X.d g‖ := by positivity
  exact (le_add_of_nonneg_left zero_le_one).trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (le_add_of_nonneg_right u)
      (Nat.one_le_pow 4 _ (NeZero.pos (X.size N))))

end ExactContacts.Marked
