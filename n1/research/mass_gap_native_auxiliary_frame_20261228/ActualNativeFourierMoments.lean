import Mathlib
namespace XuGap.ActualNativeFourierMoments
noncomputable section
open Filter Topology
open scoped BigOperators
variable {L V:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]

/-- Imaginary-axis exponential Taylor bound valid for every real
argument, so no size-dependent cutoff of the displacement sum. -/
theorem imaginary_exp_remainder (x:ℝ) :
    ‖Complex.exp (Complex.I*(x:ℂ))-1-Complex.I*(x:ℂ)‖≤3*x^2 := by
  have hx : ‖Complex.I*(x:ℂ)‖=|x|:=by rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases h:|x|≤1
  · have hh:=Complex.norm_exp_sub_one_sub_id_le (by rwa [hx] : ‖Complex.I*(x:ℂ)‖≤1)
    rw [hx,sq_abs] at hh
    nlinarith [sq_nonneg x]
  · have hgt : 1 < |x| :=lt_of_not_ge h
    have he : ‖Complex.exp (Complex.I*(x:ℂ))‖=1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    calc
      _≤‖Complex.exp (Complex.I*(x:ℂ))-1‖+‖Complex.I*(x:ℂ)‖:=norm_sub_le _ _
      _≤‖Complex.exp (Complex.I*(x:ℂ))‖+‖(1:ℂ)‖+‖Complex.I*(x:ℂ)‖:=add_le_add_right (norm_sub_le _ _) _
      _≤_:=by rw [he,norm_one,hx,←sq_abs x]; nlinarith

def symbolLine (K:L→V) (r:L→ℝ) (t:ℝ) : V :=
  ∑' j:L, Complex.exp (Complex.I*((t*r j:ℝ):ℂ)) • K j

def firstMoment (K:L→V) (r:L→ℝ) : V :=
  ∑' j:L,(Complex.I*(r j:ℂ)) • K j

omit [CompleteSpace V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem symbolLine_zero (K:L→V) (r:L→ℝ) : symbolLine K r 0=∑' j:L,K j := by
  simp [symbolLine]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V] in
theorem symbolLine_term_norm (K:L→V) (r:L→ℝ) (t:ℝ) (j:L) :
    ‖Complex.exp (Complex.I*((t*r j:ℝ):ℂ)) • K j‖=‖K j‖ := by
  rw [norm_smul,Complex.norm_exp]
  have hz : (Complex.I * ((t*r j:ℝ):ℂ)).re=0 := by simp [Complex.mul_re]
  rw [hz,Real.exp_zero,one_mul]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V] in
theorem firstMoment_term_norm (K:L→V) (r:L→ℝ) (j:L) :
    ‖(Complex.I*(r j:ℂ)) • K j‖=abs (r j)*‖K j‖ := by
  rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

omit [CompleteSpace V] in
theorem fourier_term_remainder (K:L→V) (r:L→ℝ) (t:ℝ) (j:L) :
    ‖Complex.exp (Complex.I*((t*r j:ℝ):ℂ)) • K j-K j-t • ((Complex.I*(r j:ℂ)) • K j)‖≤(3*t^2)*((r j)^2*‖K j‖) := by
  have he : Complex.exp (Complex.I*((t*r j:ℝ):ℂ)) • K j-K j-t • ((Complex.I*(r j:ℂ)) • K j) =
      (Complex.exp (Complex.I*((t*r j:ℝ):ℂ))-1-Complex.I*((t*r j:ℝ):ℂ)) • K j := by
    rw [sub_smul,sub_smul,one_smul,←smul_assoc,Complex.real_smul]
    push_cast
    congr 1
    ring_nf
  rw [he,norm_smul]
  exact (mul_le_mul_of_nonneg_right (imaginary_exp_remainder (t*r j)) (norm_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem symbolLine_quadratic (K:L→V) (r:L→ℝ)
    (h0:Summable (fun j:L=>‖K j‖))
    (h1:Summable (fun j:L=>abs (r j) * ‖K j‖))
    (h2:Summable (fun j:L=>(r j)^2*‖K j‖)) (t:ℝ) :
    ‖symbolLine K r t-symbolLine K r 0-t • firstMoment K r‖≤
      (3*(∑' j:L,(r j)^2*‖K j‖))*t^2 := by
  let F (j:L):V:=Complex.exp (Complex.I*((t*r j:ℝ):ℂ)) • K j
  let G (j:L):V:=((Complex.I*(r j:ℂ))) • K j
  have hF : Summable F := Summable.of_norm (h0.congr (fun j=>(symbolLine_term_norm K r t j).symm))
  have hG : Summable G := Summable.of_norm (h1.congr (fun j=>(firstMoment_term_norm K r j).symm))
  have hG' : Summable (fun j=>t • G j) := hG.const_smul t
  have hbound (j:L) : ‖F j-K j-t • G j‖≤(3*t^2)*((r j)^2*‖K j‖) :=
    fourier_term_remainder K r t j
  have hR : Summable (fun j=>‖F j-K j-t • G j‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hbound (h2.mul_left _)
  rw [symbolLine_zero]
  change ‖(∑' j,F j)-(∑' j,K j)-t • (∑' j,G j)‖≤_
  rw [←hG.tsum_const_smul,←hF.tsum_sub (Summable.of_norm h0),←(hF.sub (Summable.of_norm h0)).tsum_sub hG']
  calc
    _≤∑' j:L,‖F j-K j-t • G j‖:=norm_tsum_le_tsum_norm hR
    _≤∑' j:L,(3*t^2)*((r j)^2*‖K j‖):=hR.tsum_le_tsum hbound (h2.mul_left _)
    _=_:=by rw [tsum_mul_left]; ring

theorem symbolLine_deriv (K:L→V) (r:L→ℝ)
    (h0:Summable (fun j:L=>‖K j‖))
    (h1:Summable (fun j:L=>abs (r j) * ‖K j‖))
    (h2:Summable (fun j:L=>(r j)^2*‖K j‖)) :
    HasDerivAt (symbolLine K r) (firstMoment K r) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  let M:ℝ:=3*(∑' j:L,(r j)^2*‖K j‖)
  have ht : Tendsto (fun t:ℝ=>‖t‖*M) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_id.norm.tendsto (0:ℝ)).mul_const M).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he:t≠0:=ht
  rw [zero_add,←inv_smul_smul₀ he (firstMoment K r),←smul_sub,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr he)]
  have hh:=symbolLine_quadratic K r h0 h1 h2 t
  refine hh.trans_eq ?_
  rw [Real.norm_eq_abs,←sq_abs t]
  unfold M
  ring

/-- If the original analytic symbol is represented by its absolutely
summable Fourier coefficients, the genuine zero and derivative force
the corresponding zeroth and first moments. No fitted moments. -/
theorem moments_of_symbol (K:L→V) (r:L→ℝ)
    (h0:Summable (fun j:L=>‖K j‖))
    (h1:Summable (fun j:L=>abs (r j)*‖K j‖))
    (h2:Summable (fun j:L=>(r j)^2*‖K j‖))
    (φ:ℝ→V) (a:V) (heq:φ=symbolLine K r) (hz:φ 0=0)
    (hd:HasDerivAt φ a 0) :
    (∑' j:L,K j)=0 ∧ firstMoment K r=a := by
  rw [heq,symbolLine_zero] at hz
  rw [heq] at hd
  exact ⟨hz,(symbolLine_deriv K r h0 h1 h2).unique hd⟩

#print axioms symbolLine_term_norm
#print axioms firstMoment_term_norm
#print axioms fourier_term_remainder
#print axioms moments_of_symbol
#print axioms imaginary_exp_remainder
#print axioms symbolLine_zero
#print axioms symbolLine_quadratic
#print axioms symbolLine_deriv
end
end XuGap.ActualNativeFourierMoments
