import Mathlib
namespace XuGap.NativeSmoothTaylorIntegral947
noncomputable section
open Set MeasureTheory intervalIntegral
open scoped BigOperators
variable {V E:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exact Banach-space Taylor remainder on the genuine line between
the two chart points, with the second derivative evaluated at the
actual translated point (no pointwise sup introduced). -/
theorem smooth_taylor_integral (f:V→E) (hf:ContDiff ℝ 2 f) (x v:V) :
    f (x+v)-f x-fderiv ℝ f x v=
      ∫ t in (0:ℝ)..1,(1-t) • (fderiv ℝ (fderiv ℝ f) (x+t•v)) v v := by
  let y (t:ℝ):V:=x+t•v
  let d (t:ℝ):E:=fderiv ℝ f (y t) v
  let d2 (t:ℝ):E:=fderiv ℝ (fderiv ℝ f) (y t) v v
  let g (t:ℝ):E:=(1-t)•d t+f (y t)
  have hy (t:ℝ):HasDerivAt y v t:=by
    simpa [y] using ((hasDerivAt_id t).smul_const v).const_add x
  have hF (t:ℝ): HasDerivAt (fun t=>f (y t)) (d t) t:=by
    exact ((hf.differentiable (by norm_num) (y t)).hasFDerivAt.comp_hasDerivAt t (hy t))
  have hd (t:ℝ): HasDerivAt d (d2 t) t:=by
    have hfd:=((hf.fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).differentiable (by norm_num) (y t)).hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t (hfd.comp_hasDerivAt t (hy t)))
  have hg (t:ℝ):HasDerivAt g ((1-t)•d2 t) t:=by
    have ht : HasDerivAt (fun t:ℝ=>1-t) (-1) t:=by simpa using (hasDerivAt_id t).const_sub 1
    have h:= (ht.smul (hd t)).add (hF t)
    convert h using 1
    simp [neg_one_smul,add_comm]
  have hdc : Continuous d2 :=by
    unfold d2 y
    exact ((((hf.fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).fderiv_right (by norm_num : 0+1≤(1:WithTop ℕ∞))).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const).clm_apply continuous_const
  have hi : IntervalIntegrable (fun t=>(1-t)•d2 t) volume 0 1:=
    (continuous_const.sub continuous_id |>.smul hdc).intervalIntegrable _ _
  have hh:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hg t) hi
  change f (x+v)-f x-fderiv ℝ f x v=∫ t in (0:ℝ)..1,(1-t)•d2 t
  rw [hh]
  simp [g,d,y]
  abel

end
end XuGap.NativeSmoothTaylorIntegral947
#print axioms XuGap.NativeSmoothTaylorIntegral947.smooth_taylor_integral
