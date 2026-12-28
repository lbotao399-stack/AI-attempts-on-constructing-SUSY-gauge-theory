import XuGap.MagneticTheta947
namespace XuGap.MagneticThetaJointDiff947
noncomputable section
open XuGap.MagneticLandauFourierSynthesis947 XuGap.MagneticTheta947

def coordCLM (a b:ℂ) : (ℝ×ℝ)→L[ℝ]ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a+(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

theorem coordCLM_apply (a b:ℂ) (v:ℝ×ℝ) : coordCLM a b v=v.1 • a+v.2 • b := rfl

theorem coordCLM_norm (a b:ℂ) : ‖coordCLM a b‖≤‖a‖+‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  intro v
  rw [coordCLM_apply]
  calc
    _ ≤ ‖v.1 • a‖+‖v.2 • b‖ := norm_add_le _ _
    _ = ‖v.1‖*‖a‖+‖v.2‖*‖b‖ := by rw [norm_smul,norm_smul]
    _ ≤ ‖v‖*‖a‖+‖v‖*‖b‖ := add_le_add
      (mul_le_mul_of_nonneg_right (norm_fst_le _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (norm_snd_le _) (norm_nonneg _))
    _ = _ := by ring

def weightedTerm (m:ℕ) (A:ℤ→ℂ) (p:ℕ) (k:ℤ) (z:ℝ×ℝ) : ℂ :=
  (k:ℂ)^p * (gaussianCoeff m A k z.1 * fourier k (z.2:UnitAddCircle))

def weightedTheta (m:ℕ) (A:ℤ→ℂ) (p:ℕ) (z:ℝ×ℝ) : ℂ :=
  ∑' k:ℤ, weightedTerm m A p k z

def termDx (m:ℕ) (A:ℤ→ℂ) (p:ℕ) (k:ℤ) (z:ℝ×ℝ) : ℂ :=
  (-(2*(Real.pi:ℂ)*((m:ℂ)*(z.1:ℂ)-(k:ℂ))))*weightedTerm m A p k z

def termDy (m:ℕ) (A:ℤ→ℂ) (p:ℕ) (k:ℤ) (z:ℝ×ℝ) : ℂ :=
  (2*(Real.pi:ℂ)*Complex.I*(k:ℂ))*weightedTerm m A p k z

/-- Each genuine Gaussian Fourier theta term has its full real
two-coordinate Fréchet derivative, with x/y coefficients kept exact. -/
theorem weightedTerm_fderiv (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (p:ℕ) (k:ℤ) (z:ℝ×ℝ) :
    HasFDerivAt (weightedTerm m A p k) (coordCLM (termDx m A p k z) (termDy m A p k z)) z := by
  have hx := (gaussianCoeff_deriv m hm A k z.1).hasFDerivAt.comp z
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hy0 := hasDerivAt_fourier (1:ℝ) k z.2
  have hy := hy0.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h := (hx.mul hy).const_mul ((k:ℂ)^p)
  have he : coordCLM (termDx m A p k z) (termDy m A p k z) =
      (k:ℂ)^p • (gaussianCoeff m A k z.1 •
        ((ContinuousLinearMap.smulRight (1:ℝ→L[ℝ]ℝ) (2*(Real.pi:ℂ)*Complex.I*(k:ℂ)/(1:ℂ)*fourier k (z.2:UnitAddCircle))).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ))+
        fourier k (z.2:UnitAddCircle) •
        ((ContinuousLinearMap.smulRight (1:ℝ→L[ℝ]ℝ) ((-(2*Real.pi*((m:ℝ)*z.1-(k:ℝ)))) • gaussianCoeff m A k z.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ))) := by
    apply ContinuousLinearMap.ext
    intro v
    change v.1 • termDx m A p k z+v.2 • termDy m A p k z =
      (k:ℂ)^p*(gaussianCoeff m A k z.1*(v.2 • (2*(Real.pi:ℂ)*Complex.I*(k:ℂ)/(1:ℂ)*fourier k (z.2:UnitAddCircle)))+
        fourier k (z.2:UnitAddCircle)*(v.1 • ((-(2*Real.pi*((m:ℝ)*z.1-(k:ℝ)))) • gaussianCoeff m A k z.1)))
    unfold termDx termDy weightedTerm
    simp only [Complex.real_smul,div_one]
    push_cast
    ring
  rw [he]
  exact h

theorem weightedTerm_norm (m:ℕ) (A:ℤ→ℂ) (p:ℕ) (k:ℤ) (z:ℝ×ℝ) :
    ‖weightedTerm m A p k z‖=(k.natAbs:ℝ)^p*‖gaussianCoeff m A k z.1‖ := by
  unfold weightedTerm
  rw [norm_mul,norm_pow,theta_term_norm m A z.1 z.2 k,Complex.norm_intCast,Int.cast_natAbs,Int.cast_abs]

theorem weightedTerm_summable (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C:ℝ)
    (hA:∀ k,‖A k‖≤C) (p:ℕ) (z:ℝ×ℝ) :
    Summable (fun k:ℤ=>weightedTerm m A p k z) := by
  apply Summable.of_norm
  simp_rw [weightedTerm_norm]
  exact gaussianCoeff_poly_summable m hm A C z.1 hA p

private theorem termDx_factor_bound (m:ℕ) (R:ℝ) (k:ℤ) (z:ℝ×ℝ)
    (hz:|z.1| ≤R) :
    ‖-(2*(Real.pi:ℂ)*((m:ℂ)*(z.1:ℂ)-(k:ℂ)))‖≤2*Real.pi*((m:ℝ)*R+k.natAbs) := by
  have he : -(2*(Real.pi:ℂ)*((m:ℂ)*(z.1:ℂ)-(k:ℂ))) =
      ((-(2*Real.pi*((m:ℝ)*z.1-(k:ℝ))):ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ |(m:ℝ)*z.1| +|(k:ℝ)| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul,abs_of_nonneg (by positivity : 0≤(m:ℝ)),Int.cast_natAbs,Int.cast_abs]; gcongr

private theorem termDy_factor_norm (k:ℤ) :
    ‖2*(Real.pi:ℂ)*Complex.I*(k:ℂ)‖=2*Real.pi*k.natAbs := by
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_intCast,Int.cast_natAbs,Int.cast_abs]
  norm_num

/-- True locally uniform summable polynomial-Gaussian envelope for the
full first derivative of each weighted theta term, not just separate
pointwise x/y series. -/
theorem weightedTerm_deriv_bound (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C R:ℝ)
    (hA:∀ k,‖A k‖≤C) (p:ℕ) (k:ℤ) (z:ℝ×ℝ) (hz:|z.1| ≤R) :
    ‖coordCLM (termDx m A p k z) (termDy m A p k z)‖ ≤
      (2*Real.pi*((m:ℝ)*R+2*k.natAbs))*(k.natAbs:ℝ)^p*
        (Real.exp (Real.pi*(m:ℝ)*R^2)*C)*Real.exp (-(Real.pi/(2*(m:ℝ)))*k.natAbs) := by
  have hC : 0≤C := (norm_nonneg _).trans (hA 0)
  have hR : 0≤R := (abs_nonneg _).trans hz
  have hB := gaussianCoeff_uniform_tail m hm A C R z.1 k hA hz
  calc
    _ ≤ ‖termDx m A p k z‖+‖termDy m A p k z‖ := coordCLM_norm _ _
    _ ≤ (2*Real.pi*((m:ℝ)*R+k.natAbs))*‖weightedTerm m A p k z‖+
          (2*Real.pi*k.natAbs)*‖weightedTerm m A p k z‖ := by
      unfold termDx termDy
      rw [norm_mul,norm_mul,termDy_factor_norm]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (termDx_factor_bound m R k z hz) (norm_nonneg _)) _
    _ = (2*Real.pi*((m:ℝ)*R+2*k.natAbs))*((k.natAbs:ℝ)^p*‖gaussianCoeff m A k z.1‖) := by
      rw [weightedTerm_norm]; ring
    _ ≤ _ := by
      calc
        _ ≤ (2*Real.pi*((m:ℝ)*R+2*k.natAbs))*((k.natAbs:ℝ)^p*
          ((Real.exp (Real.pi*(m:ℝ)*R^2)*C)*Real.exp (-(Real.pi/(2*(m:ℝ)))*k.natAbs))) := by
          gcongr
        _ = _ := by ring

theorem derivative_majorant_summable (m:ℕ) (hm:0 < m) (C R:ℝ) (p:ℕ) :
    Summable (fun k:ℤ=>(2*Real.pi*((m:ℝ)*R+2*k.natAbs))*(k.natAbs:ℝ)^p*
      (Real.exp (Real.pi*(m:ℝ)*R^2)*C)*Real.exp (-(Real.pi/(2*(m:ℝ)))*k.natAbs)) := by
  let B := Real.exp (Real.pi*(m:ℝ)*R^2)*C
  let d := Real.pi/(2*(m:ℝ))
  have hd : 0<d := by dsimp [d]; positivity
  have h0 := (int_poly_exp_summable p d hd).mul_left (2*Real.pi*(m:ℝ)*R*B)
  have h1 := (int_poly_exp_summable (p+1) d hd).mul_left (4*Real.pi*B)
  apply (h0.add h1).congr
  intro k
  dsimp [B,d]
  rw [pow_succ]
  ring

/-- Actual joint weighted theta cover is differentiable in both
coordinates simultaneously on every compact vertical strip, with the
derivative given by the normally convergent full CLM series. -/
theorem weightedTheta_fderiv_tsum (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C:ℝ)
    (hA:∀ k,‖A k‖≤C) (p:ℕ) (z:ℝ×ℝ) :
    HasFDerivAt (weightedTheta m A p)
      (∑' k:ℤ,coordCLM (termDx m A p k z) (termDy m A p k z)) z := by
  let R:=|z.1| +1
  let S := Set.Ioo (z.1-1) (z.1+1) ×ˢ (Set.univ:Set ℝ)
  have hz : z∈S := ⟨⟨by linarith,by linarith⟩,Set.mem_univ _⟩
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hSc : IsPreconnected S := isPreconnected_Ioo.prod isPreconnected_univ
  unfold weightedTheta
  apply hasFDerivAt_tsum_of_isPreconnected (derivative_majorant_summable m hm C R p) hS hSc
    (fun k x _=>weightedTerm_fderiv m hm A p k x) _ hz
    (weightedTerm_summable m hm A C hA p z) hz
  intro k x hx
  apply weightedTerm_deriv_bound m hm A C R hA p k x
  dsimp [R]
  rw [abs_le]
  constructor <;> linarith [hx.1.1,hx.1.2,le_abs_self z.1,neg_abs_le z.1]

private theorem termDx_split (m:ℕ) (A:ℤ→ℂ) (p:ℕ) (k:ℤ) (z:ℝ×ℝ) :
    termDx m A p k z=2*(Real.pi:ℂ)*weightedTerm m A (p+1) k z-
      2*(Real.pi:ℂ)*(m:ℂ)*(z.1:ℂ)*weightedTerm m A p k z := by
  unfold termDx weightedTerm
  rw [pow_succ]
  ring

private theorem termDy_split (m:ℕ) (A:ℤ→ℂ) (p:ℕ) (k:ℤ) (z:ℝ×ℝ) :
    termDy m A p k z=2*(Real.pi:ℂ)*Complex.I*weightedTerm m A (p+1) k z := by
  unfold termDy weightedTerm
  rw [pow_succ]
  ring

/-- Actual full derivative matrix of the normally convergent weighted
theta cover, using only the two next genuine Fourier weights. -/
theorem weightedTheta_fderiv_apply (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C:ℝ)
    (hA:∀ k,‖A k‖≤C) (p:ℕ) (z v:ℝ×ℝ) :
    fderiv ℝ (weightedTheta m A p) z v =
      v.1 • (2*(Real.pi:ℂ)*weightedTheta m A (p+1) z-
        2*(Real.pi:ℂ)*(m:ℂ)*(z.1:ℂ)*weightedTheta m A p z)+
      v.2 • (2*(Real.pi:ℂ)*Complex.I*weightedTheta m A (p+1) z) := by
  have hs := Summable.of_norm_bounded _ (derivative_majorant_summable m hm C |z.1| p)
    (fun k=>weightedTerm_deriv_bound m hm A C |z.1| hA p k z le_rfl)
  rw [(weightedTheta_fderiv_tsum m hm A C hA p z).fderiv]
  change (ContinuousLinearMap.apply ℝ ℂ v) (∑' k:ℤ,coordCLM (termDx m A p k z) (termDy m A p k z))=_
  rw [(ContinuousLinearMap.apply ℝ ℂ v).map_tsum hs]
  simp only [ContinuousLinearMap.apply_apply,coordCLM_apply]
  have h0:=weightedTerm_summable m hm A C hA p z
  have h1:=weightedTerm_summable m hm A C hA (p+1) z
  have hX : Summable (fun k=>termDx m A p k z) := by
    simp_rw [termDx_split]
    exact (h1.mul_left _).sub (h0.mul_left _)
  have hY : Summable (fun k=>termDy m A p k z) := by
    simp_rw [termDy_split]
    exact h1.mul_left _
  simp only [Complex.real_smul]
  rw [(hX.mul_left (v.1:ℂ)).tsum_add (hY.mul_left (v.2:ℂ))]
  simp only [Complex.real_smul,tsum_mul_left]
  simp_rw [termDx_split,termDy_split]
  rw [(h1.mul_left _).tsum_sub (h0.mul_left _)]
  simp only [tsum_mul_left,weightedTheta]

/-- The entire reconstructed theta family is genuinely C¹ on its
real two-coordinate cover, not merely separately differentiable. -/
theorem weightedTheta_contDiff_one (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C:ℝ)
    (hA:∀ k,‖A k‖≤C) (p:ℕ) : ContDiff ℝ 1 (weightedTheta m A p) := by
  have hd (q:ℕ) : Differentiable ℝ (weightedTheta m A q) :=
    fun z=>(weightedTheta_fderiv_tsum m hm A C hA q z).differentiableAt
  rw [←zero_add (1:WithTop ℕ∞),contDiff_succ_iff_fderiv_apply]
  refine ⟨hd p,by simp,?_⟩
  intro v
  simp_rw [weightedTheta_fderiv_apply m hm A C hA p]
  apply contDiff_zero.mpr
  have hc0 := (hd p).continuous
  have hc1 := (hd (p+1)).continuous
  exact ((continuous_const.mul hc1).sub ((continuous_const.mul
    (Complex.continuous_ofReal.comp continuous_fst)).mul hc0)).const_smul _ |>.add
    ((continuous_const.mul hc1).const_smul _)

/-- Actual C² regularity of every weighted theta on the joint real
cover. Reuse the C¹ result on the next Fourier weight; no assumed
analyticity or elliptic regularity. -/
theorem weightedTheta_contDiff_two (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C:ℝ)
    (hA:∀ k,‖A k‖≤C) (p:ℕ) : ContDiff ℝ 2 (weightedTheta m A p) := by
  have h0 := weightedTheta_contDiff_one m hm A C hA p
  have h1 := weightedTheta_contDiff_one m hm A C hA (p+1)
  rw [show (2:WithTop ℕ∞)=1+1 by norm_num,contDiff_succ_iff_fderiv_apply]
  refine ⟨h0.differentiable (by norm_num),by simp,?_⟩
  intro v
  simp_rw [weightedTheta_fderiv_apply m hm A C hA p]
  have hcast : ContDiff ℝ 1 (fun z:ℝ×ℝ=>(z.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact ((contDiff_const.mul h1).sub ((contDiff_const.mul hcast).mul h0)).const_smul _ |>.add
    ((contDiff_const.mul h1).const_smul _)

theorem theta_joint_contDiff_two (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C:ℝ)
    (hA:∀ k,‖A k‖≤C) :
    ContDiff ℝ 2 (fun z:ℝ×ℝ=>theta m A z.1 z.2) := by
  have he : weightedTheta m A 0=(fun z:ℝ×ℝ=>theta m A z.1 z.2) := by
    funext z
    simp [weightedTheta,weightedTerm,theta]
  rw [←he]
  exact weightedTheta_contDiff_two m hm A C hA 0

end
end XuGap.MagneticThetaJointDiff947
#print axioms XuGap.MagneticThetaJointDiff947.coordCLM_apply
#print axioms XuGap.MagneticThetaJointDiff947.coordCLM_norm
#print axioms XuGap.MagneticThetaJointDiff947.weightedTerm_fderiv

#print axioms XuGap.MagneticThetaJointDiff947.weightedTerm_norm
#print axioms XuGap.MagneticThetaJointDiff947.weightedTerm_summable
#print axioms XuGap.MagneticThetaJointDiff947.weightedTerm_deriv_bound
#print axioms XuGap.MagneticThetaJointDiff947.derivative_majorant_summable
#print axioms XuGap.MagneticThetaJointDiff947.weightedTheta_fderiv_tsum

#print axioms XuGap.MagneticThetaJointDiff947.weightedTheta_fderiv_apply
#print axioms XuGap.MagneticThetaJointDiff947.weightedTheta_contDiff_one
#print axioms XuGap.MagneticThetaJointDiff947.weightedTheta_contDiff_two
#print axioms XuGap.MagneticThetaJointDiff947.theta_joint_contDiff_two
