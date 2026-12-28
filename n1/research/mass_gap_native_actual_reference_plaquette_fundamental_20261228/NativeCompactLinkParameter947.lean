import XuGap.NativeCompactParameterTaylor947
namespace XuGap.NativeCompactLinkParameter947
noncomputable section
open Set
open XuGap.NativeCompactParameterTaylor947
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def paramTangent (f:ℝ×E→F) (x:E):F:=fderiv ℝ f (0,x) (1,0)

/-- Uniform actual h-affine Taylor on a fixed spatial ball. The
same parameter map is used at every nearby basepoint; the
constant follows from compact true C², not a site-count estimate. -/
theorem compact_link_parameter (f:ℝ×E→F) (hf:ContDiff ℝ 2 f) (c:F)
    (hzero:∀ x,f (0,x)=c) (R:ℝ) (hR:0≤R):
    ∃ C:ℝ,0≤C ∧
      (∀ h:ℝ,0≤h→h≤1→∀ x,‖x‖≤R→‖f (h,x)-c‖≤C*h) ∧
      (∀ h:ℝ,0≤h→h≤1→∀ x y,‖x‖≤R→‖y‖≤R→‖x-y‖≤h→
        ‖f (h,x)-f (h,y)‖≤C*h^2):=by
  obtain ⟨M,L,hM,hL,hB,hD⟩:=compact_derivative_bounds f hf (R+2)
  let a:=paramTangent f
  have h0mem(x:E)(hx:‖x‖≤R):(0,x)∈Metric.closedBall (0:ℝ×E) (R+2):=by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    simp only [norm_zero]
    exact max_le (by linarith) (by linarith)
  have htNorm(x:E)(hx:‖x‖≤R):‖a x‖≤M:=by
    exact ((fderiv ℝ f (0,x)).le_opNorm (1,0)).trans
      (by rw [Prod.norm_def,norm_one,norm_zero,max_eq_left (by norm_num: (0:ℝ)≤1),mul_one];exact hB _ (h0mem x hx))
  have htLip(x y:E)(hx:‖x‖≤R)(hy:‖y‖≤R):‖a x-a y‖≤L*‖x-y‖:=by
    change ‖(fderiv ℝ f (0,x)-fderiv ℝ f (0,y)) (1,0)‖≤_
    refine ((fderiv ℝ f (0,x)-fderiv ℝ f (0,y)).le_opNorm (1,0)).trans ?_
    rw [Prod.norm_def,norm_one,norm_zero,max_eq_left (by norm_num: (0:ℝ)≤1),mul_one]
    have hh:=hD _ (h0mem x hx) _ (h0mem y hy)
    change ‖fderiv ℝ f (0,x)-fderiv ℝ f (0,y)‖≤L*‖((0-0:ℝ),x-y)‖ at hh
    rw [Prod.norm_def,sub_self,norm_zero,max_eq_right (norm_nonneg _)] at hh
    exact hh
  have hTaylor(h:ℝ)(hh:0≤h)(hh1:h≤1)(x:E)(hx:‖x‖≤R):
      ‖f (h,x)-c-h • a x‖≤L*h^2:=by
    have hnorm:‖(h,x)-(0,x)‖=h:=by
      change ‖((h-0:ℝ),x-x)‖=h
      rw [Prod.norm_def,sub_zero,sub_self,norm_zero,Real.norm_eq_abs,abs_of_nonneg hh,max_eq_left hh]
    have hb:∀ z∈Metric.closedBall (0,x) ‖(h,x)-(0,x)‖,
      ‖fderiv ℝ f z-fderiv ℝ f (0,x)‖≤L*‖z-(0,x)‖:=by
      intro z hz
      apply hD _ _ _ (h0mem x hx)
      rw [Metric.mem_closedBall,dist_zero_right]
      rw [Metric.mem_closedBall,dist_eq_norm,hnorm] at hz
      have hnorm0:‖((0:ℝ),x)‖≤R:=by rw [Prod.norm_def,norm_zero];exact max_le hR hx
      have hh':‖z‖≤‖z-(0,x)‖+‖((0:ℝ),x)‖:=by
        have h:=norm_add_le (z-(0,x)) (0,x)
        rwa [sub_add_cancel] at h
      linarith
    have ht:=compact_taylor_quadratic f (hf.differentiable (by norm_num)) (0,x) (h,x) L hL hb
    rw [hnorm,hzero] at ht
    have hvec:(h,x)-(0,x)=h • ((1:ℝ),(0:E)):=by
      ext <;> simp
    rw [hvec,map_smul] at ht
    exact ht
  refine ⟨M+3*L,by positivity,?_,?_⟩
  · intro h hh hh1 x hx
    calc
      _≤‖f (h,x)-c-h • a x‖+‖h • a x‖:=by
        have hh':=norm_add_le (f (h,x)-c-h • a x) (h • a x)
        rwa [sub_add_cancel] at hh'
      _≤L*h^2+h*M:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh];exact add_le_add (hTaylor h hh hh1 x hx) (mul_le_mul_of_nonneg_left (htNorm x hx) hh)
      _≤(M+3*L)*h:=by nlinarith [mul_le_mul_of_nonneg_left hh1 hh,mul_nonneg hL hh]
  · intro h hh hh1 x y hx hy hxy
    have he:f (h,x)-f (h,y)=(f (h,x)-c-h • a x)+h • (a x-a y)-
      (f (h,y)-c-h • a y):=by rw [smul_sub];abel
    rw [he]
    have hm:‖h • (a x-a y)‖≤L*h^2:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
      exact (mul_le_mul_of_nonneg_left (htLip x y hx hy) hh).trans (by nlinarith [mul_le_mul_of_nonneg_left hxy (mul_nonneg hh hL)])
    have h1:=norm_sub_le ((f (h,x)-c-h • a x)+h • (a x-a y)) (f (h,y)-c-h • a y)
    have h2:=norm_add_le (f (h,x)-c-h • a x) (h • (a x-a y))
    nlinarith [hTaylor h hh hh1 x hx,hTaylor h hh hh1 y hy,mul_nonneg hM (sq_nonneg h)]

end
end XuGap.NativeCompactLinkParameter947
#print axioms XuGap.NativeCompactLinkParameter947.compact_link_parameter
