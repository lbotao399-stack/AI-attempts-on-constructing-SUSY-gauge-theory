import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
One common marginal per joined diagram. Only the frozen kernel times
the leading noise has to be odd. No evenness of the actual kernel is used.
-/

noncomputable section
namespace XuGap.Sprint02
open MeasureTheory MeasureTheory.Measure

variable {Z E : Type} [AddCommGroup Z] [MeasurableSpace Z] [MeasurableNeg Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (μ : Measure Z) [IsNegInvariant μ]

theorem frozen_noise (K₀ : Z → E →L[ℝ] E) (noise : Z → E)
    (even : ∀ z, K₀ (-z) = K₀ z) (odd : ∀ z, noise (-z) = -noise z) :
    (∫ z, K₀ z (noise z) ∂μ) = 0 := by
  have e := integral_neg_eq_self (fun z => K₀ z (noise z)) μ
  simp only [even, odd, map_neg, integral_neg] at e
  have hz : (2 : ℝ) • (∫ z, K₀ z (noise z) ∂μ) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp e.symm
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

def slicePrice (K K₀ : Z → E →L[ℝ] E) (d : E) (noise rem : Z → E) (z : Z) : ℝ :=
  ‖K z - K₀ z‖ * (‖d‖ + ‖noise z‖) + ‖K z‖ * ‖rem z‖

omit [AddCommGroup Z] [MeasurableSpace Z] [MeasurableNeg Z] in
theorem slice_defect (K K₀ : Z → E →L[ℝ] E) (d : E) (noise rem : Z → E) (z : Z) :
    ‖K z (d + noise z + rem z) - K₀ z d - K₀ z (noise z)‖ ≤
      slicePrice K K₀ d noise rem z := by
  have he : K z (d + noise z + rem z) - K₀ z d - K₀ z (noise z) =
      (K z - K₀ z) (d + noise z) + K z (rem z) := by
    simp only [map_add, ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (((K z - K₀ z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))) ((K z).le_opNorm _))

/-- Even cutoffs, frozen contractions and even density derivatives
can be part of K₀. The remaining kernel and chart errors are paid
before any change of marginal or factorization of overlapping lists. -/
theorem slice_comparison (K K₀ : Z → E →L[ℝ] E) (d : E) (noise rem : Z → E)
    (even : ∀ z, K₀ (-z) = K₀ z) (odd : ∀ z, noise (-z) = -noise z)
    (ha : Integrable (fun z => K z (d + noise z + rem z)) μ)
    (hf : Integrable (fun z => K₀ z d) μ)
    (hn : Integrable (fun z => K₀ z (noise z)) μ)
    (hp : Integrable (slicePrice K K₀ d noise rem) μ) :
    ‖(∫ z, K z (d + noise z + rem z) ∂μ) - (∫ z, K₀ z d ∂μ)‖ ≤
      ∫ z, slicePrice K K₀ d noise rem z ∂μ := by
  have ht := norm_integral_le_of_norm_le hp
    (Filter.Eventually.of_forall (slice_defect K K₀ d noise rem))
  have hi : Integrable (fun z => K z (d + noise z + rem z) - K₀ z d) μ := ha.sub hf
  rw [integral_sub hi hn, integral_sub ha hf, frozen_noise μ K₀ noise even odd,
    sub_zero] at ht
  exact ht

end XuGap.Sprint02

#print axioms XuGap.Sprint02.frozen_noise
#print axioms XuGap.Sprint02.slice_defect
#print axioms XuGap.Sprint02.slice_comparison
