import ActualHistoryC3QuadraticCore432
import Mathlib.Analysis.Real.Sqrt

/-! Exact finite Euclidean bilinear cap from actual entry strip
bound. Dimension is the physical fixed three-form roster. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualHistVecL1Bound432 {I:Type}[Fintype I](z:I→ℂ):
    (∑i,‖z i‖)≤Real.sqrt (Fintype.card I)*Real.sqrt (actualHistVecNormSq432 z):=by
  have h:=Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ:Finset I) (fun _=>1) (fun i=>‖z i‖)
  simpa [actualHistVecNormSq432] using h

theorem actualHistVecBilinearEntryCap432 {I:Type}[Fintype I]
    (B:Matrix I I ℂ)(C:ℝ)(hc:0≤C)(hB:∀i j,‖B i j‖≤C)(z w:I→ℂ):
    ‖actualHistVecPair432 z (B*ᵥ w)‖≤
      ((Fintype.card I:ℝ)*C)*Real.sqrt (actualHistVecNormSq432 z)*
        Real.sqrt (actualHistVecNormSq432 w):=by
  have hsum:‖actualHistVecPair432 z (B*ᵥ w)‖≤
      (∑i,‖z i‖)*(∑j,‖w j‖)*C:=by
    unfold actualHistVecPair432 dotProduct Matrix.mulVec
    calc
      _≤∑i: I, ‖star z i * ∑j: I, B i j*w j‖:=norm_sum_le _ _
      _≤∑i:I,‖z i‖*(∑j:I,C*‖w j‖):=by
        apply Finset.sum_le_sum
        intro i _
        simp only [norm_mul,Pi.star_apply,norm_star]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB i j) (norm_nonneg _)))
      _=_:=by simp only [←Finset.mul_sum,←Finset.sum_mul]; ring
  have hz:=actualHistVecL1Bound432 z
  have hw:=actualHistVecL1Bound432 w
  have h1:=mul_le_mul hz hw (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (by positivity)
  have h2:=mul_le_mul_of_nonneg_right h1 hc
  have hn:0≤(Fintype.card I:ℝ):=by positivity
  have hs:Real.sqrt (Fintype.card I:ℝ)*Real.sqrt (Fintype.card I:ℝ)=Fintype.card I:=
    Real.mul_self_sqrt hn
  refine hsum.trans (h2.trans_eq ?_)
  calc
    _=(Real.sqrt (Fintype.card I:ℝ)*Real.sqrt (Fintype.card I:ℝ))*C*
      Real.sqrt (actualHistVecNormSq432 z)*Real.sqrt (actualHistVecNormSq432 w):=by ring
    _=_:=by rw [hs]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistVecBilinearEntryCap432
