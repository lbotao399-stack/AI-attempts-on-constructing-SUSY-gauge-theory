import XuGap.ActualU03RadiusBudget948

/-! Original r_s=x_s/(1+log x_s)^30 monotone with reserve. -/
noncomputable section
namespace XuGap.ActualU03RadiusGrowth948
open Set
open XuGap.ActualU03RadiusBudget948

theorem radius_deriv (x:ℝ) (hx:0<x) (hZ:0<Z x) :
    HasDerivAt radius ((Z x)⁻¹^30*(1-30/Z x)) x := by
  have hz : HasDerivAt Z x⁻¹ x := (Real.hasDerivAt_log hx.ne').const_add 1
  have hp := hz.pow 30
  have hh := (hasDerivAt_id x).div hp (pow_ne_zero _ hZ.ne')
  convert hh using 1
  rw [show id x=x from rfl]
  field_simp [hx.ne',hZ.ne']
  ring

theorem radius_growth (x y:ℝ) (hx:0<x) (hxy:x≤y) (hZ:60≤Z x) :
    (y-x)/(2*(Z y)^30)≤radius y-radius x := by
  have hy:0<y:=hx.trans_le hxy
  let c:ℝ:=1/(2*(Z y)^30)
  let f:ℝ→ℝ:=fun t=>radius t-c*t
  have hxz(t:ℝ)(ht:t∈Icc x y):0<t ∧ 60≤Z t ∧ Z t≤Z y := by
    have ht0:=hx.trans_le ht.1
    refine ⟨ht0,?_,?_⟩
    · exact hZ.trans (add_le_add_left (Real.log_le_log hx ht.1) 1)
    · exact add_le_add_left (Real.log_le_log ht0 ht.2) 1
  have hdiff(t:ℝ)(ht:t∈Icc x y):
      HasDerivAt f ((Z t)⁻¹^30*(1-30/Z t)-c) t := by
    have h:=hxz t ht
    have hct:HasDerivAt (fun t:ℝ=>c*t) c t := by simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul c)
    exact (radius_deriv t h.1 (by linarith [h.2.1])).sub hct
  have hn(t:ℝ)(ht:t∈Icc x y):0≤(Z t)⁻¹^30*(1-30/Z t)-c := by
    obtain ⟨ht0,h1,h2⟩:=hxz t ht
    have htZ:0<Z t:=by linarith
    have hyZ:0<Z y:=htZ.trans_le h2
    have hA:1/2≤1-30/Z t:=by
      have a:30/Z t≤(1:ℝ)/2:=(div_le_iff₀ htZ).2 (by linarith)
      linarith
    have hB:(Z y)⁻¹^30≤(Z t)⁻¹^30:=pow_le_pow_left₀ (by positivity)
      (inv_anti₀ htZ h2) _
    have e:=mul_le_mul hB hA (by norm_num : (0:ℝ)≤1/2) (by positivity : 0≤(Z t)⁻¹^30)
    have e' : (Z y)⁻¹^30*(1/2)=c:=by unfold c; rw [inv_pow]; ring
    linarith
  have hm:MonotoneOn f (Icc x y):=monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht=>(hdiff t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht=>by rw [(hdiff t (interior_subset ht)).deriv];exact hn t (interior_subset ht))
  have he:=hm ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy
  change radius x-c*x≤radius y-c*y at he
  calc
    _=c*(y-x):=by unfold c; ring
    _≤_:=by linarith

end XuGap.ActualU03RadiusGrowth948
end
#print axioms XuGap.ActualU03RadiusGrowth948.radius_deriv
#print axioms XuGap.ActualU03RadiusGrowth948.radius_growth
