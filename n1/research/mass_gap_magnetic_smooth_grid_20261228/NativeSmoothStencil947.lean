import Mathlib
namespace XuGap.NativeSmoothStencil947
noncomputable section
open Set
open Metric
open scoped BigOperators

variable {V E:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative actual second-moment Taylor remainder on a smooth
reference chart. A uniform Hessian bound on the SAME closed chart ball
suffices; no compactness/subsequence or asymptotic expansion is assumed. -/
theorem taylor_remainder_ball (f:V→E) (hf:ContDiff ℝ 2 f) (x y:V) (M:ℝ)
    (hM:∀ z∈closedBall x ‖y-x‖,‖fderiv ℝ (fderiv ℝ f) z‖≤M) :
    ‖f y-f x-fderiv ℝ f x (y-x)‖≤M*‖y-x‖^2 := by
  let S := closedBall x ‖y-x‖
  have hS : Convex ℝ S := convex_closedBall _ _
  have hx : x∈S := by simp [S]
  have hy : y∈S := by simp [S,dist_eq_norm]
  have hd := hf.differentiable (by norm_num)
  have hdd := (hf.fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).differentiable (by norm_num)
  have hdiff (z:V) (hz:z∈S) : ‖fderiv ℝ f z-fderiv ℝ f x‖≤M*‖z-x‖ :=
    hS.norm_image_sub_le_of_norm_fderiv_le (fun _ _=>hdd _) hM hx hz
  let g : V→E := fun z=>f z-f x-fderiv ℝ f x (z-x)
  have hg (z:V) : HasFDerivAt g (fderiv ℝ f z-fderiv ℝ f x) z := by
    have h := ((hd z).hasFDerivAt.sub_const (f x)).sub
      ((fderiv ℝ f x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x))
    simpa [g] using h
  have hM0 : 0≤M := (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)).trans (hM x hx)
  have hbound (z:V) (hz:z∈S) : ‖fderiv ℝ f z-fderiv ℝ f x‖≤M*‖y-x‖ := by
    have h := hdiff z hz
    have hz' : ‖z-x‖≤‖y-x‖ := by simpa [S,dist_eq_norm] using hz
    exact h.trans (mul_le_mul_of_nonneg_left hz' hM0)
  have h := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z _=>(hg z).hasFDerivWithinAt) hbound hx hy
  have hg0 : g x=0 := by simp [g]
  rw [hg0,sub_zero] at h
  unfold g at h
  convert h using 1
  ring

/-- Actual finite stencil consistency after the constant and first
moments are kept exact. Remainder is bounded by the second moment of
the same original stencil, not a count of lattice positions. This
applies to the finite periodic native overlap kernel after its actual
moment and Hessian estimates. -/
theorem finite_stencil_second_moment {I:Type*} (S:Finset I)
    (f:V→E) (hf:ContDiff ℝ 2 f) (K:I→E→L[ℝ]E) (δ:I→V)
    (x:V) (h M:ℝ) (hh:0≤h)
    (hM:∀ i∈S,∀ z∈closedBall x ‖(x+h • δ i)-x‖,‖fderiv ℝ (fderiv ℝ f) z‖≤M)
    (h0:∑ i∈S,K i (f x)=0) :
    ‖(∑ i∈S,K i (f (x+h • δ i)))-h • (∑ i∈S,K i (fderiv ℝ f x (δ i)))‖≤
      M*h^2*(∑ i∈S,‖K i‖*‖δ i‖^2) := by
  have he : (∑ i∈S,K i (f (x+h • δ i)))-h • (∑ i∈S,K i (fderiv ℝ f x (δ i))) =
      ∑ i∈S,K i (f (x+h • δ i)-f x-fderiv ℝ f x (h • δ i)) := by
    simp only [map_sub,map_smul,Finset.sum_sub_distrib,←Finset.smul_sum,h0,sub_zero]
  rw [he]
  calc
    _ ≤ ∑ i∈S,‖K i (f (x+h • δ i)-f x-fderiv ℝ f x (h • δ i))‖ := norm_sum_le _ _
    _ ≤ ∑ i∈S, M*h^2*(‖K i‖*‖δ i‖^2) := by
      apply Finset.sum_le_sum
      intro i hi
      have ht := taylor_remainder_ball f hf x (x+h • δ i) M (hM i hi)
      rw [add_sub_cancel_left] at ht
      calc
        _ ≤ ‖K i‖*‖f (x+h • δ i)-f x-fderiv ℝ f x (h • δ i)‖ :=
          (K i).le_opNorm _
        _ ≤ ‖K i‖*(M*‖h • δ i‖^2) := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]; ring
    _ = _ := by rw [Finset.mul_sum]

end
end XuGap.NativeSmoothStencil947
#print axioms XuGap.NativeSmoothStencil947.taylor_remainder_ball
#print axioms XuGap.NativeSmoothStencil947.finite_stencil_second_moment
