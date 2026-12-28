import XuGap.ActualNativeComplexWilson
namespace XuGap.ActualNativeWilsonScaledDenominator
noncomputable section
open Set Complex
open scoped BigOperators
open XuGap.ActualNativeComplexWilson XuGap.ActualNativeComplexAlias XuGap.ActualNativeStripSeparation

def complexZ (q:Fin 4→ℂ) (i:Fin 4) : ℂ :=1-Complex.cos (q i)
def complexT (q:Fin 4→ℂ) : ℂ :=∑ i:Fin 4,complexZ q i

/-- Sine has a first-order zero with a uniform true derivative
envelope on the complex strip. -/
theorem sin_order_one (z:ℂ) (hz:|z.im|≤1) :
    ‖Complex.sin z‖≤Real.exp 1*‖z‖ := by
  have h:=Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=Complex.sin) (fun w _=>Complex.differentiable_sin.differentiableAt)
    (fun w hw=>by
      rw [Complex.deriv_sin]
      exact (cos_strip_upper w).trans (Real.exp_le_exp.mpr hw))
    (closedStrip_convex 1) (by simp [closedStrip]: (0:ℂ)∈closedStrip 1) (show z∈closedStrip 1 from hz)
  simpa using h

theorem one_minus_cos_order_two (z:ℂ) (hz:|z.im|≤1) :
    ‖1-Complex.cos z‖≤(Real.exp 1)^2/2*‖z‖^2 :=by
  have he : 1-Complex.cos z=2*Complex.sin (z/2)^2 :=by
    have h:=Complex.cos_two_mul' (z/2)
    rw [show 2*(z/2)=z by ring] at h
    linear_combination -h - (Complex.sin_sq_add_cos_sq (z/2))
  rw [he,norm_mul,norm_pow,show ‖(2:ℂ)‖=2 by norm_num]
  have hp:|(z/2).im|≤1:=by
    rw [show (z/2).im=z.im/2 by simp [Complex.div_im],abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    linarith
  have h:=pow_le_pow_left₀ (norm_nonneg _) (sin_order_one (z/2) hp) 2
  rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num] at h
  nlinarith only [h]

theorem complexQZ_identity (q:Fin 4→ℂ) :
    complexQ q = 1+(complexT q)^2-∑ i:Fin 4,(complexZ q i)^2:=by
  have h (i:Fin 4) : Complex.sin (q i)^2=2*complexZ q i-(complexZ q i)^2 :=by
    unfold complexZ
    linear_combination Complex.sin_sq_add_cos_sq (q i)
  unfold complexQ
  rw [show complexW q=complexT q-1 from rfl]
  simp_rw [h,Finset.sum_sub_distrib,←Finset.mul_sum]
  unfold complexT
  ring

/-- Actual positive logarithmic root never crosses the wrong half-plane. -/
theorem complexOmega_re_nonneg (q:Fin 4→ℂ) : 0≤(complexOmega q).re:=by
  unfold complexOmega
  rw [Complex.exp_re,show (Complex.log (complexQ q)/2).im=(complexQ q).arg/2 by simp [Complex.div_im,Complex.log_im]]
  exact mul_nonneg (Real.exp_pos _).le
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Complex.neg_pi_lt_arg (complexQ q)])
      (by linarith [Complex.arg_le_pi (complexQ q)]))

theorem complexOmega_add_one_lower (q:Fin 4→ℂ) : 1≤‖complexOmega q+1‖:=by
  have h:=Complex.abs_re_le_norm (complexOmega q+1)
  rw [Complex.add_re,Complex.one_re,abs_of_nonneg (by linarith [complexOmega_re_nonneg q])] at h
  linarith [complexOmega_re_nonneg q]

theorem complexOmega_sub_one_bound (q:Fin 4→ℂ) (hq:∀ i,|(q i).im|≤uniformWidth) :
    ‖complexOmega q-1‖≤‖complexQ q-1‖:=by
  have he:(complexOmega q-1)*(complexOmega q+1)=complexQ q-1:=by
    rw [←complexOmega_square q hq]
    ring
  rw [←he,norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (complexOmega_add_one_lower q)

theorem complexW_add_one (q:Fin 4→ℂ) : complexW q=complexT q-1:=rfl

/-- The literal removable denominator ω+k has a quadratic uniform bound
on the complex strip, established before scaling the principal q=p/M. -/
theorem omegaPlusW_order_two (q:Fin 4→ℂ) (hq:∀ i,|(q i).im|≤uniformWidth) :
    ‖complexOmega q+complexW q‖≤
      (1+5*(1+Real.exp 1))*((Real.exp 1)^2/2)*(∑ i:Fin 4,‖q i‖^2) := by
  let S : ℝ :=∑ i:Fin 4,‖complexZ q i‖
  let B : ℝ :=1+Real.exp 1
  have hZi (i:Fin 4) : ‖complexZ q i‖≤B:=by
    unfold complexZ B
    exact (norm_sub_le _ _).trans (by
      rw [norm_one]
      exact add_le_add_left ((cos_strip_upper (q i)).trans (Real.exp_le_exp.mpr (by linarith [hq i,uniformWidth_le_half]))) 1)
  have hS : 0≤S:=Finset.sum_nonneg fun _ _=>norm_nonneg _
  have hT : ‖complexT q‖≤S:=norm_sum_le _ _
  have hS4 : S≤4*B :=by
    unfold S
    calc
      _ ≤∑ _i:Fin 4,B:=Finset.sum_le_sum fun i _=>hZi i
      _=_:=by simp
  have hT2 : ‖complexT q‖^2≤4*B*S:=by
    have hT4:=hT.trans hS4
    nlinarith [mul_le_mul hT4 hT (norm_nonneg (complexT q)) (show 0≤4*B by positivity)]
  have hZ2 : ‖∑ i:Fin 4,(complexZ q i)^2‖≤B*S:=by
    apply (norm_sum_le _ _).trans
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_pow,pow_two]
    exact mul_le_mul_of_nonneg_right (hZi i) (norm_nonneg _)
  have hQ : ‖complexQ q-1‖≤5*B*S:=by
    rw [complexQZ_identity,show 1+complexT q^2-(∑ i:Fin 4,(complexZ q i)^2)-1=
        complexT q^2-(∑ i:Fin 4,(complexZ q i)^2) by ring]
    have h:=norm_sub_le (complexT q^2) (∑ i:Fin 4,(complexZ q i)^2)
    rw [norm_pow] at h
    nlinarith [h,hT2,hZ2]
  have hO:=complexOmega_sub_one_bound q hq
  have htotal : ‖complexOmega q+complexW q‖≤(1+5*B)*S:=by
    rw [complexW_add_one,show complexOmega q+(complexT q-1)=
      (complexOmega q-1)+complexT q by ring]
    have h:=norm_add_le (complexOmega q-1) (complexT q)
    nlinarith [h,hO,hQ,hT]
  have hs: S≤(Real.exp 1)^2/2*(∑ i:Fin 4,‖q i‖^2):=by
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact one_minus_cos_order_two (q i) (by linarith [hq i,uniformWidth_le_half])
  exact htotal.trans (by
    have h:=mul_le_mul_of_nonneg_left hs (show 0≤1+5*B by positivity)
    unfold B at h
    simpa only [mul_assoc] using h)

/-- The actual scaled principal denominator D=M²(ω(p/M)+k(p/M)).
All M≥1 use the same constant. -/
theorem scaled_principal_denominator (M:ℕ) (hM:0<M) (p:Fin 4→ℂ)
    (hp:∀ i,|(p i).im|≤uniformWidth) :
    ‖(M:ℂ)^2*(complexOmega (fun i=>p i/(M:ℂ))+complexW (fun i=>p i/(M:ℂ)))‖ ≤
      (1+5*(1+Real.exp 1))*((Real.exp 1)^2/2)*(∑ i:Fin 4,‖p i‖^2) :=by
  have hm : 0<(M:ℝ):=by exact_mod_cast hM
  have hm1 : 1≤(M:ℝ):=by exact_mod_cast hM
  have hq (i:Fin 4) : |(p i/(M:ℂ)).im|≤uniformWidth:=by
    rw [show (p i/(M:ℂ)).im=(p i).im/(M:ℝ) by
      rw [Complex.div_im];simp;field_simp;ring,abs_div,abs_of_pos hm]
    exact (div_le_self (abs_nonneg _) hm1).trans (hp i)
  have h:=omegaPlusW_order_two (fun i=>p i/(M:ℂ)) hq
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  simp_rw [norm_div,Complex.norm_natCast,div_pow] at h
  have heq : (∑ i:Fin 4, ‖p i‖^2/(M:ℝ)^2)=(∑ i:Fin 4,‖p i‖^2)/(M:ℝ)^2 :=by
    rw [Finset.sum_div]
  rw [heq] at h
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (M:ℝ))
  convert hh using 1
  field_simp [hm.ne']
  ring

#print axioms XuGap.ActualNativeWilsonScaledDenominator.sin_order_one
#print axioms XuGap.ActualNativeWilsonScaledDenominator.one_minus_cos_order_two
#print axioms XuGap.ActualNativeWilsonScaledDenominator.complexQZ_identity
#print axioms XuGap.ActualNativeWilsonScaledDenominator.complexOmega_re_nonneg
#print axioms XuGap.ActualNativeWilsonScaledDenominator.complexOmega_add_one_lower
#print axioms XuGap.ActualNativeWilsonScaledDenominator.complexOmega_sub_one_bound
#print axioms XuGap.ActualNativeWilsonScaledDenominator.complexW_add_one
#print axioms XuGap.ActualNativeWilsonScaledDenominator.omegaPlusW_order_two
#print axioms XuGap.ActualNativeWilsonScaledDenominator.scaled_principal_denominator
end
end XuGap.ActualNativeWilsonScaledDenominator
